/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Physlib.Mathematics.SpecialFunctions.EllipticIntegral
/-!

# The Jacobi amplitude

This file may eventually be upstreamed to Mathlib.

## i. Overview

For a parameter `m < 1` the incomplete elliptic integral of the first kind
`F(φ, m) = ∫ ψ in 0..φ, (1 - m sin² ψ) ^ (-1/2)` is a strictly increasing bijection of the real
line. Its inverse is the Jacobi amplitude `am(u, m)`, which solves the differential equation

`am' = √(1 - m sin² am)`, `am(0, m) = 0`,

and advances by `π` when `u` advances by `2 K(m)`.

The amplitude enters physics through the simple pendulum: the angle of a pendulum which swings
with the amplitude `θ₀` is `θ = 2 arcsin (sin (θ₀/2) sin (am (u, sin² (θ₀/2))))`, where `u` is an
affine function of the time.

All results assume `m < 1`. For `m ≥ 1` the integral `F` is not the classical one, and the
definition has no meaning.

## ii. Key results

- `jacobiAm` : the Jacobi amplitude, the inverse function of `incompleteEllipticF`.
- `hasDerivAt_jacobiAm` : the differential equation of the amplitude.
- `contDiff_jacobiAm` : the amplitude is smooth.
- `jacobiAm_add_two_mul_completeEllipticK` : the amplitude advances by `π` over `2 K(m)`.

## iii. Table of contents

- A. Definition and special values
- B. The differential equation and smoothness
- C. Increase over a period

## iv. References

* M. Abramowitz, I. A. Stegun, Handbook of Mathematical Functions, §17.2 (the incomplete integral
  and the amplitude, in the parameter convention). [ref: abramowitz_stegun_1964]
-/

@[expose] public section

namespace Real

variable {m : ℝ}

/-!

## A. Definition and special values

-/

/-- The Jacobi amplitude `am(u, m)`: the angle `φ` with `F(φ, m) = u`, for a parameter `m < 1`. -/
noncomputable def jacobiAm (m : ℝ) : ℝ → ℝ := Function.invFun (incompleteEllipticF m)

@[simp]
lemma incompleteEllipticF_jacobiAm (hm : m < 1) (u : ℝ) :
    incompleteEllipticF m (jacobiAm m u) = u :=
  Function.rightInverse_invFun (bijective_incompleteEllipticF hm).surjective u

@[simp]
lemma jacobiAm_incompleteEllipticF (hm : m < 1) (φ : ℝ) :
    jacobiAm m (incompleteEllipticF m φ) = φ :=
  Function.leftInverse_invFun (bijective_incompleteEllipticF hm).injective φ

lemma jacobiAm_zero (hm : m < 1) : jacobiAm m 0 = 0 := by
  simpa using jacobiAm_incompleteEllipticF hm 0

/-- The amplitude is a right angle at `u = K(m)`. -/
lemma jacobiAm_completeEllipticK (hm : m < 1) : jacobiAm m (completeEllipticK m) = π / 2 := by
  simpa using jacobiAm_incompleteEllipticF hm (π / 2)

/-!

## B. The differential equation and smoothness

-/

lemma strictMono_jacobiAm (hm : m < 1) : StrictMono (jacobiAm m) := fun u v h => by
  rwa [← (strictMono_incompleteEllipticF hm).lt_iff_lt, incompleteEllipticF_jacobiAm hm,
    incompleteEllipticF_jacobiAm hm]

lemma continuous_jacobiAm (hm : m < 1) : Continuous (jacobiAm m) :=
  (strictMono_jacobiAm hm).monotone.continuous_of_surjective fun φ =>
    ⟨_, jacobiAm_incompleteEllipticF hm φ⟩

/-- The differential equation of the Jacobi amplitude, `am' = √(1 - m sin² am)`. -/
lemma hasDerivAt_jacobiAm (hm : m < 1) (u : ℝ) :
    HasDerivAt (jacobiAm m) (√(1 - m * sin (jacobiAm m u) ^ 2)) u := by
  have h0 := completeEllipticK_radicand_pos hm (jacobiAm m u)
  refine ((hasDerivAt_incompleteEllipticF hm (jacobiAm m u)).of_local_left_inverse
    (continuous_jacobiAm hm).continuousAt (rpow_pos_of_pos h0 _).ne'
    (.of_forall (incompleteEllipticF_jacobiAm hm))).congr_deriv ?_
  rw [rpow_neg h0.le, inv_inv, sqrt_eq_rpow]

lemma contDiff_jacobiAm (hm : m < 1) (n : ℕ∞) : ContDiff ℝ n (jacobiAm m) := by
  refine contDiff_iff_forall_nat_le.2 fun k hk => ?_
  have hd := hasDerivAt_jacobiAm hm
  induction k with
  | zero => exact contDiff_zero.2 (continuous_jacobiAm hm)
  | succ k ih =>
    refine (contDiff_succ_iff_deriv (n := (k : ℕ∞))).2
      ⟨fun u => (hd u).differentiableAt, by simp, ?_⟩
    rw [funext fun u => (hd u).deriv]
    have ih' := ih (le_trans (by exact_mod_cast k.le_succ) hk)
    exact (contDiff_const.sub (contDiff_const.mul (ih'.sin.pow 2))).sqrt fun u =>
      (completeEllipticK_radicand_pos hm _).ne'

/-!

## C. Increase over a period

-/

/-- The amplitude advances by `π` when its argument advances by `2 K(m)`. -/
lemma jacobiAm_add_two_mul_completeEllipticK (hm : m < 1) (u : ℝ) :
    jacobiAm m (u + 2 * completeEllipticK m) = jacobiAm m u + π := by
  apply (strictMono_incompleteEllipticF hm).injective
  rw [incompleteEllipticF_add_pi hm, incompleteEllipticF_jacobiAm hm,
    incompleteEllipticF_jacobiAm hm]

/-- The amplitude advances by a full turn when its argument advances by `4 K(m)`. -/
lemma jacobiAm_add_four_mul_completeEllipticK (hm : m < 1) (u : ℝ) :
    jacobiAm m (u + 4 * completeEllipticK m) = jacobiAm m u + 2 * π := by
  rw [show u + 4 * completeEllipticK m = u + 2 * completeEllipticK m + 2 * completeEllipticK m by
    ring, jacobiAm_add_two_mul_completeEllipticK hm, jacobiAm_add_two_mul_completeEllipticK hm]
  ring

end Real
