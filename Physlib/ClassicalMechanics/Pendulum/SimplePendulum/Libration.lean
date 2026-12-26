/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula
public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution
public import Physlib.Mathematics.SpecialFunctions.JacobiAmplitude
/-!

# The libration of the simple pendulum in closed form

## i. Overview

A simple pendulum released from rest at an angle `θ₀` with `|θ₀| < π` swings back and forth. Its
motion is known in closed form: with the parameter `m = sin² (θ₀/2)`,

`θ(t) = 2 arcsin (sin (θ₀/2) sin φ(t))`, `φ(t) = am (ω t + K(m), m)`,

where `am` is the Jacobi amplitude `Real.jacobiAm`, `K` the complete elliptic integral
`Real.completeEllipticK` and `ω = √(g/ℓ)`. The phase `φ` is the angle of the classical
substitution `sin (θ/2) = sin (θ₀/2) sin φ`; it starts at `π/2` and always increases.

This file defines the curve and proves that it is a solution of the equation of motion for all
time, released from rest at `θ₀`. By uniqueness it is the only one, so that a statement about the
closed form is a statement about every pendulum released from rest at `θ₀`. In particular the
phase advances by `2π` during the time `4 √(ℓ/g) K(m)`, which is therefore the period.

## ii. Key results

- `SimplePendulum.librationPhase` : the phase `φ(t)`.
- `SimplePendulum.libration` : the motion released from rest at `θ₀`, in closed form.
- `SimplePendulum.isSolution_libration` : it solves the equation of motion for all time.
- `SimplePendulum.IsSolution.eq_libration` : every solution released from rest at `θ₀` is this
  one.
- `SimplePendulum.IsSolution.isLeast_period` : for `θ₀ ≠ 0` the least positive period of such a
  solution is `SimplePendulum.periodFormula θ₀`.

## iii. Table of contents

- A. The phase
- B. The angle
  - B.1. Definition and the half angle
  - B.2. The angular velocity and the angular acceleration
- C. The motion
  - C.1. Definition and initial data
  - C.2. The equation of motion
  - C.3. Uniqueness
- D. The period
  - D.1. The phase over a period
  - D.2. The return to the initial angle
  - D.3. The period of a pendulum released from rest

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §11, Problem 1 (the substitution
  `sin (θ/2) = sin (θ₀/2) sin φ`, and the period). [ref: landau_mechanics]
-/

@[expose] public section

namespace ClassicalMechanics
open Real Time
open scoped ContDiff

namespace SimplePendulum

variable (S : SimplePendulum) {θ₀ : ℝ}

/-!

## A. The phase

-/

/-- The phase `φ` of the libration of amplitude `θ₀`, the angle for which
  `sin (θ/2) = sin (θ₀/2) sin φ`: it is `am (ω τ + K(m), m)` with `m = sin² (θ₀/2)`. -/
noncomputable def librationPhase (θ₀ τ : ℝ) : ℝ :=
  jacobiAm (sin (θ₀ / 2) ^ 2) (S.ω * τ + completeEllipticK (sin (θ₀ / 2) ^ 2))

/-- The pendulum is released at the phase `π / 2`. -/
lemma librationPhase_zero (hθ₀ : |θ₀| < π) : S.librationPhase θ₀ 0 = π / 2 := by
  rw [librationPhase, mul_zero, zero_add, jacobiAm_completeEllipticK (sin_half_sq_lt_one hθ₀)]

lemma strictMono_librationPhase (hθ₀ : |θ₀| < π) : StrictMono (S.librationPhase θ₀) :=
  fun _ _ h => strictMono_jacobiAm (sin_half_sq_lt_one hθ₀)
    (by simpa using (mul_lt_mul_iff_right₀ S.ω_pos).2 h)

/-- The phase moves at the rate `ω √(1 - sin² (θ₀/2) sin² φ)`. -/
lemma hasDerivAt_librationPhase (hθ₀ : |θ₀| < π) (τ : ℝ) :
    HasDerivAt (S.librationPhase θ₀)
      (S.ω * √(1 - sin (θ₀ / 2) ^ 2 * sin (S.librationPhase θ₀ τ) ^ 2)) τ := by
  have h := (hasDerivAt_jacobiAm (sin_half_sq_lt_one hθ₀) _).comp τ
    (((hasDerivAt_id τ).const_mul S.ω).add_const (completeEllipticK (sin (θ₀ / 2) ^ 2)))
  exact h.congr_deriv (by simp only [librationPhase, id_eq, mul_one]; ring)

lemma contDiff_librationPhase (hθ₀ : |θ₀| < π) : ContDiff ℝ ∞ (S.librationPhase θ₀) :=
  (contDiff_jacobiAm (sin_half_sq_lt_one hθ₀) ⊤).comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)

/-!

## B. The angle

-/

/-!

### B.1. Definition and the half angle

-/

/-- The angle `2 arcsin (sin (θ₀/2) sin φ)` of the libration of amplitude `θ₀`, as a function of a
  real variable. -/
noncomputable def librationAngle (θ₀ τ : ℝ) : ℝ :=
  2 * arcsin (sin (θ₀ / 2) * sin (S.librationPhase θ₀ τ))

lemma librationAngle_zero (hθ₀ : |θ₀| < π) : S.librationAngle θ₀ 0 = θ₀ := by
  have h := abs_lt.mp hθ₀
  rw [librationAngle, S.librationPhase_zero hθ₀, sin_pi_div_two, mul_one,
    arcsin_sin (by linarith) (by linarith)]
  ring

/-- The sine of the half angle has absolute value less than one. -/
lemma abs_sin_half_mul_sin_lt_one (hθ₀ : |θ₀| < π) (φ : ℝ) : |sin (θ₀ / 2) * sin φ| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, mul_pow]
  linarith [completeEllipticK_radicand_pos (sin_half_sq_lt_one hθ₀) φ]

/-- The sine of the angle, by the formula for the sine of twice an angle. -/
lemma sin_librationAngle (hθ₀ : |θ₀| < π) (τ : ℝ) :
    sin (S.librationAngle θ₀ τ) = 2 * (sin (θ₀ / 2) * sin (S.librationPhase θ₀ τ)) *
      √(1 - sin (θ₀ / 2) ^ 2 * sin (S.librationPhase θ₀ τ) ^ 2) := by
  have h := abs_lt.mp (abs_sin_half_mul_sin_lt_one hθ₀ (S.librationPhase θ₀ τ))
  rw [librationAngle, sin_two_mul, sin_arcsin h.1.le h.2.le, cos_arcsin, mul_pow]

/-!

### B.2. The angular velocity and the angular acceleration

-/

/-- The angular velocity of the libration is `2 ω sin (θ₀/2) cos φ`. -/
lemma hasDerivAt_librationAngle (hθ₀ : |θ₀| < π) (τ : ℝ) :
    HasDerivAt (S.librationAngle θ₀)
      (2 * S.ω * sin (θ₀ / 2) * cos (S.librationPhase θ₀ τ)) τ := by
  have h := abs_lt.mp (abs_sin_half_mul_sin_lt_one hθ₀ (S.librationPhase θ₀ τ))
  have hpos := completeEllipticK_radicand_pos (sin_half_sq_lt_one hθ₀) (S.librationPhase θ₀ τ)
  refine (((hasDerivAt_arcsin h.1.ne' h.2.ne).comp τ
    ((S.hasDerivAt_librationPhase hθ₀ τ).sin.const_mul _)).const_mul 2).congr_deriv ?_
  have hne := (sqrt_pos.2 hpos).ne'
  rw [mul_pow]
  field_simp

/-- The angular acceleration of the libration is `-ω² sin θ`. -/
lemma hasDerivAt_librationAngle_velocity (hθ₀ : |θ₀| < π) (τ : ℝ) :
    HasDerivAt (fun τ => 2 * S.ω * sin (θ₀ / 2) * cos (S.librationPhase θ₀ τ))
      (-(S.ω ^ 2 * sin (S.librationAngle θ₀ τ))) τ := by
  refine ((S.hasDerivAt_librationPhase hθ₀ τ).cos.const_mul _).congr_deriv ?_
  rw [S.sin_librationAngle hθ₀]
  ring

lemma contDiff_librationAngle (hθ₀ : |θ₀| < π) : ContDiff ℝ ∞ (S.librationAngle θ₀) := by
  refine contDiff_const.mul (contDiff_iff_contDiffAt.2 fun τ => ?_)
  have h := abs_lt.mp (abs_sin_half_mul_sin_lt_one hθ₀ (S.librationPhase θ₀ τ))
  exact ContDiffAt.comp (g := arcsin) τ (contDiffAt_arcsin h.1.ne' h.2.ne)
    (contDiff_const.mul (S.contDiff_librationPhase hθ₀).sin).contDiffAt

/-!

## C. The motion

-/

/-!

### C.1. Definition and initial data

-/

/-- The motion of the simple pendulum released from rest at the angle `θ₀`, in closed form. -/
noncomputable def libration (θ₀ : ℝ) : Time → EuclideanSpace ℝ (Fin 1) :=
  fun t => S.librationAngle θ₀ t.val • EuclideanSpace.single 0 1

@[simp]
lemma libration_apply (θ₀ : ℝ) (t : Time) : S.libration θ₀ t 0 = S.librationAngle θ₀ t.val := by
  simp [libration]

lemma libration_at_zero (hθ₀ : |θ₀| < π) : S.libration θ₀ 0 = EuclideanSpace.single 0 θ₀ := by
  ext i
  fin_cases i
  simp [S.librationAngle_zero hθ₀]

lemma libration_velocity (hθ₀ : |θ₀| < π) :
    ∂ₜ (S.libration θ₀) = fun t =>
      (2 * S.ω * sin (θ₀ / 2) * cos (S.librationPhase θ₀ t.val)) • EuclideanSpace.single 0 1 :=
  funext fun t => deriv_comp_toRealCLE_of_hasDerivAt
    (fun τ => S.librationAngle θ₀ τ • EuclideanSpace.single 0 1) t _
    ((S.hasDerivAt_librationAngle hθ₀ t.val).smul_const _)

/-- The libration starts from rest. -/
lemma libration_velocity_at_zero (hθ₀ : |θ₀| < π) : ∂ₜ (S.libration θ₀) 0 = 0 := by
  simp [S.libration_velocity hθ₀, S.librationPhase_zero hθ₀]

/-!

### C.2. The equation of motion

-/

/-- The angular acceleration of the libration is `-ω² sin θ`. -/
lemma libration_acceleration (hθ₀ : |θ₀| < π) (t : Time) : ∂ₜ (∂ₜ (S.libration θ₀)) t =
    -(S.ω ^ 2 * sin (S.librationAngle θ₀ t.val)) • EuclideanSpace.single 0 1 := by
  rw [S.libration_velocity hθ₀]
  exact deriv_comp_toRealCLE_of_hasDerivAt (fun τ =>
    (2 * S.ω * sin (θ₀ / 2) * cos (S.librationPhase θ₀ τ)) • EuclideanSpace.single 0 1) t _
    ((S.hasDerivAt_librationAngle_velocity hθ₀ t.val).smul_const _)

/-- The closed form is a solution of the equation of motion of the simple pendulum, for all
  time. -/
lemma isSolution_libration (hθ₀ : |θ₀| < π) : S.IsSolution (S.libration θ₀) := by
  refine ⟨((S.contDiff_librationAngle hθ₀).comp toRealCLE.contDiff).smul contDiff_const,
    (S.equationOfMotion_iff_scalar _).2 fun t => ?_⟩
  simp [S.libration_acceleration hθ₀]

/-!

### C.3. Uniqueness

-/

/-- Every solution released from rest at the angle `θ₀`, with `|θ₀| < π`, is the libration in
  closed form. -/
lemma IsSolution.eq_libration {S : SimplePendulum} {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π) :
    θ = S.libration θ₀ := by
  refine h.eq_of_initial (S.isSolution_libration hθ₀) ?_ ?_
  · rw [S.libration_at_zero hθ₀, ← hx0]
    ext i
    fin_cases i
    simp
  · rw [hv0, S.libration_velocity_at_zero hθ₀]

/-!

## D. The period

-/

/-!

### D.1. The phase over a period

-/

/-- The argument of the Jacobi amplitude advances by `4 K(m)` during the time `periodFormula`. -/
lemma ω_mul_periodFormula (θ₀ : ℝ) :
    S.ω * S.periodFormula θ₀ = 4 * completeEllipticK (sin (θ₀ / 2) ^ 2) := by
  have h : √(S.g / S.ℓ) * √(S.ℓ / S.g) = 1 := by
    rw [← sqrt_mul (div_pos S.g_pos S.ℓ_pos).le, div_mul_div_cancel₀ S.ℓ_pos.ne',
      div_self S.g_pos.ne', sqrt_one]
  rw [periodFormula, show S.ω = √(S.g / S.ℓ) from rfl]
  linear_combination 4 * completeEllipticK (sin (θ₀ / 2) ^ 2) * h

/-- The phase advances by `π` in half a period. -/
lemma librationPhase_add_half_periodFormula (hθ₀ : |θ₀| < π) (τ : ℝ) :
    S.librationPhase θ₀ (τ + S.periodFormula θ₀ / 2) = S.librationPhase θ₀ τ + π := by
  rw [librationPhase, librationPhase,
    ← jacobiAm_add_two_mul_completeEllipticK (sin_half_sq_lt_one hθ₀)]
  congr 1
  linear_combination S.ω_mul_periodFormula θ₀ / 2

/-- The phase advances by a full turn in one period. -/
lemma librationPhase_add_periodFormula (hθ₀ : |θ₀| < π) (τ : ℝ) :
    S.librationPhase θ₀ (τ + S.periodFormula θ₀) = S.librationPhase θ₀ τ + 2 * π := by
  rw [show τ + S.periodFormula θ₀ = τ + S.periodFormula θ₀ / 2 + S.periodFormula θ₀ / 2 by ring,
    S.librationPhase_add_half_periodFormula hθ₀, S.librationPhase_add_half_periodFormula hθ₀]
  ring

/-!

### D.2. The return to the initial angle

-/

/-- After half a period the pendulum is at the opposite angle. -/
lemma librationAngle_add_half_periodFormula (hθ₀ : |θ₀| < π) (τ : ℝ) :
    S.librationAngle θ₀ (τ + S.periodFormula θ₀ / 2) = -S.librationAngle θ₀ τ := by
  rw [librationAngle, librationAngle, S.librationPhase_add_half_periodFormula hθ₀, sin_add_pi,
    mul_neg, arcsin_neg, mul_neg]

/-- The libration of amplitude `θ₀` is periodic with the period `periodFormula θ₀`. -/
lemma libration_periodic (hθ₀ : |θ₀| < π) :
    Function.Periodic (S.libration θ₀) (S.periodFormula θ₀ : Time) := fun t => by
  simp only [libration, librationAngle, Time.add_val,
    S.librationPhase_add_periodFormula hθ₀, sin_add_two_pi]

/-- The pendulum does not return to its initial angle before the time `periodFormula θ₀`. -/
lemma librationAngle_ne_of_lt_periodFormula (hθ₀ : |θ₀| < π) (hne : θ₀ ≠ 0) {τ : ℝ} (h0 : 0 < τ)
    (hτ : τ < S.periodFormula θ₀) : S.librationAngle θ₀ τ ≠ θ₀ := by
  intro h
  have hb := abs_lt.mp hθ₀
  have hs : sin (θ₀ / 2) ≠ 0 := fun hs => hne (by
    linarith [(sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hs])
  have hu := abs_lt.mp (abs_sin_half_mul_sin_lt_one hθ₀ (S.librationPhase θ₀ τ))
  have h1 : sin (S.librationPhase θ₀ τ) = 1 := by
    have h2 : arcsin (sin (θ₀ / 2) * sin (S.librationPhase θ₀ τ)) = θ₀ / 2 := by
      rw [librationAngle] at h
      linarith
    have h3 := congrArg sin h2
    rw [sin_arcsin hu.1.le hu.2.le] at h3
    exact mul_left_cancel₀ hs (h3.trans (mul_one _).symm)
  obtain ⟨n, hn⟩ := sin_eq_one_iff.1 h1
  have hl := S.strictMono_librationPhase hθ₀ h0
  have hr := S.strictMono_librationPhase hθ₀ hτ
  have hT := S.librationPhase_add_periodFormula hθ₀ 0
  rw [zero_add, S.librationPhase_zero hθ₀] at hT
  rw [S.librationPhase_zero hθ₀, ← hn] at hl
  rw [hT, ← hn] at hr
  have hn0 : (0 : ℝ) < n := by nlinarith [pi_pos]
  have hn1 : (n : ℝ) < 1 := by nlinarith [pi_pos]
  norm_cast at hn0 hn1
  omega

/-!

### D.3. The period of a pendulum released from rest

-/

/-- The period of the simple pendulum: every solution released from rest at an angle `θ₀` other
  than the equilibrium, with `|θ₀| < π`, is periodic, and its least positive period is
  `periodFormula θ₀ = 4 √(ℓ/g) K(sin² (θ₀/2))`. -/
lemma IsSolution.isLeast_period {S : SimplePendulum} {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π) (hne : θ₀ ≠ 0) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic θ (T : Time)} (S.periodFormula θ₀) := by
  rw [h.eq_libration hx0 hv0 hθ₀]
  refine ⟨⟨S.periodFormula_pos (sin_half_sq_lt_one hθ₀), S.libration_periodic hθ₀⟩,
    fun T ⟨hT0, hT⟩ => ?_⟩
  by_contra! hlt
  refine S.librationAngle_ne_of_lt_periodFormula hθ₀ hne hT0 hlt ?_
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (hT 0)
  simpa [S.librationAngle_zero hθ₀] using h1

end SimplePendulum

end ClassicalMechanics

end
