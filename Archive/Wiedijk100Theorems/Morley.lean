/-
Copyright (c) 2026 Daniele Cappello. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniele Cappello
-/
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Polyrith

/-!
# Morley's trisector theorem

This file proves Theorem 84 from the [100 Theorems List](https://www.cs.ru.nl/~freek/100/):
**Morley's trisector theorem** — the three points of intersection of the adjacent
angle trisectors of any triangle form an equilateral triangle.

The main statement `Morley.morley_theorem` is phrased in an arbitrary
two-dimensional real inner product space, with unoriented angles (`∠`,
`EuclideanGeometry.angle`): if `P`, `Q`, `R` lie in the closed triangle `ABC`
and satisfy the twelve angle identities expressing that they are the pairwise
intersections of adjacent trisectors, then `dist P Q = dist Q R = dist R P`.
Companion results prove that the trisector intersections exist and are unique
(`Morley.existsUnique_of_not_collinear`) and that the Morley triangle is
nondegenerate (`Morley.nondegenerate_of_not_collinear`).

## Strategy of the proof

The heart of the proof is a polynomial identity in the spirit of Alain Connes'
algebraic proof (*A new proof of Morley's theorem*, Publ. Math. IHÉS **88**
(1998), 43–46). Work in `ℂ`. Writing the trisector directions as powers of
`p = e^{iα/3}`, `q = e^{iβ/3}` and `z = e^{iπ/3}`, the three trisector
intersection points `P₁`, `P₂`, `P₃` are characterized by linear equations
whose coefficients are polynomials in `p, q, z`; a single polynomial identity
with explicit cofactors (`Morley.affine_kernel`) then yields
`P₁ + ζ P₂ + ζ² P₃ = 0` for the cube root of unity `ζ = z²`, which forces
equilaterality (`Morley.equilateral_of_cube_root_relation`).

The classical statement is recovered in two steps. First, a ray-intersection
lemma (`Morley.rays_meet`) shows the adjacent trisectors of a positively
oriented triangle indeed meet in unique points, giving an oriented version of
the theorem together with existence, uniqueness and non-degeneracy. Second,
the unoriented hypotheses are bridged to the oriented ones: the unoriented
angle at a vertex equals `|arg|` of a ratio, and barycentric coordinates
recover the orientation sign from the convex-hull hypothesis, letting the
positively and negatively oriented cases be treated symmetrically.

Finally, the statement transports from `ℂ` to an arbitrary two-dimensional
real inner product space along a linear isometry (`Morley.toComplex`).

## Implementation notes

The proof is entirely self-contained (no axioms beyond the three standard
ones; no `sorry`, no `native_decide`, no numeric approximation). The exact
polynomial cofactors appearing in `Morley.affine_kernel` were computed
symbolically and are certified by `linear_combination`.

This file was produced by an AI system (Claude, Anthropic) directed by
Daniele Cappello; every step is checked by the Lean kernel.

## References

* [Alain Connes, *A new proof of Morley's theorem*][connes1998]
-/

namespace Morley

open Complex Module
open scoped EuclideanGeometry

open Complex in
/-- **Equilaterality criterion (Connes-style algebraic core).**
Let `ω` be a nontrivial cube root of unity. If `a + ω * b + ω² * c = 0` then
`dist a b = dist b c = dist c a`. -/
theorem equilateral_of_cube_root_relation
    (a b c ω : ℂ) (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    (h : a + ω * b + ω ^ 2 * c = 0) :
    dist a b = dist b c ∧ dist b c = dist c a := by
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have hfact : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp hfact with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hω1
    · exact h2
  have hnorm : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one hω3 (by norm_num)
  have e1 : a - b = ω ^ 2 * (b - c) := by linear_combination h - b * hsum
  have e2 : c - a = ω * (b - c) := by linear_combination -h + c * hsum
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, e1, norm_mul, norm_pow, hnorm]; ring
  · rw [dist_eq_norm, dist_eq_norm, e2, norm_mul, hnorm]; ring


set_option maxHeartbeats 4000000 in
-- the `linear_combination` certificate below carries explicit polynomial cofactors with
-- hundreds of monomials; elaborating it exceeds the default heartbeat and recursion limits
set_option maxRecDepth 100000 in
/-- **Affine core of Morley's theorem.** Under `z² − z + 1 = 0`, the Morley points
`P₁, P₂, P₃` (characterized by linear equations, with `C` the derived third vertex)
satisfy `P₁ + z² * P₂ + z⁴ * P₃ = 0` for every choice of vertices `A, B`. -/
theorem affine_kernel
    (A B C P1 P2 P3 p q z : ℂ)
    (hz : z ^ 2 - z + 1 = 0)
    (hd1 : 1 - p ^ 2 * q ^ 2 ≠ 0)
    (hdC : 1 - p ^ 6 * q ^ 6 ≠ 0)
    (hd2 : p ^ 2 - z ^ 2 ≠ 0)
    (hd3 : p ^ 2 * (q ^ 2 - z ^ 2) ≠ 0)
    (hP1 : (1 - p ^ 2 * q ^ 2) * (P1 - A) = p ^ 2 * (1 - q ^ 2) * (B - A))
    (hC : (1 - p ^ 6 * q ^ 6) * (C - A) = p ^ 6 * (1 - q ^ 6) * (B - A))
    (hP2 : (p ^ 2 - z ^ 2) * (P2 - B) = (p ^ 2 * q ^ 2 - z ^ 2) * (C - B))
    (hP3 : p ^ 2 * (q ^ 2 - z ^ 2) * (P3 - C) = z ^ 2 * (1 - p ^ 2) * (A - C)) :
    P1 + z ^ 2 * P2 + z ^ 4 * P3 = 0 := by
  have hD : (1 - p ^ 2 * q ^ 2) * ((1 - p ^ 6 * q ^ 6) *
      ((p ^ 2 - z ^ 2) * (p ^ 2 * (q ^ 2 - z ^ 2)))) ≠ 0 :=
    mul_ne_zero hd1 (mul_ne_zero hdC (mul_ne_zero hd2 hd3))
  apply mul_left_cancel₀ hD
  linear_combination (-p^10*q^8 + p^10*q^6*z^2 + p^8*q^8*z^2 - p^8*q^6*z^4 + p^4*q^2 - p^4*z^2 -
      p^2*q^2*z^2 + p^2*z^4) * hP1 + (p^10*q^10*z^2 - p^10*q^8*z^4 - p^8*q^8*z^2 + p^8*q^6*z^4 -
      p^4*q^4*z^2 + p^4*q^2*z^4 + p^2*q^2*z^2 - p^2*z^4) * hP2 + (p^10*q^8*z^4 - p^8*q^8*z^6 -
      p^8*q^6*z^4 + p^6*q^6*z^6 - p^4*q^2*z^4 + p^2*q^2*z^6 + p^2*z^4 - z^6) * hP3 +
      (-p^6*q^6*z^2 + p^4*q^4*z^6 + p^4*q^4*z^4 + p^4*q^4*z^2 - p^2*q^2*z^8 - p^2*q^2*z^6 -
      p^2*q^2*z^4 + z^8) * hC + (-A*p^12*q^8*z^4 - A*p^12*q^8*z^3 + A*p^12*q^8*z + A*p^12*q^8 +
      A*p^10*q^8*z^6 + A*p^10*q^8*z^5 + A*p^10*q^8*z^4 - A*p^10*q^8*z^2 - A*p^10*q^8*z -
      A*p^10*q^8 + A*p^10*q^6*z^4 + A*p^10*q^6*z^3 + A*p^10*q^6*z^2 - A*p^10*q^4*z^4 -
      A*p^10*q^4*z^3 - A*p^10*q^4*z^2 - A*p^8*q^8*z^6 - A*p^8*q^8*z^5 + A*p^8*q^8*z^3 +
      A*p^8*q^8*z^2 - A*p^8*q^6*z^6 - A*p^8*q^6*z^5 - A*p^8*q^6*z^4 + A*p^8*q^2*z^6 +
      A*p^8*q^2*z^5 + A*p^8*q^2*z^4 + A*p^6*q^6*z^6 + A*p^6*q^6*z^5 - A*p^6*q^6*z^3 -
      A*p^6*q^6*z^2 + A*p^6*q^2*z^4 + A*p^6*q^2*z^3 - A*p^6*q^2*z - A*p^6*q^2 - A*p^6*z^6 -
      A*p^6*z^5 + A*p^6*z^3 + A*p^6*z^2 + A*p^4*q^4*z^4 + A*p^4*q^4*z^3 + A*p^4*q^4*z^2 -
      A*p^4*q^2*z^6 - A*p^4*q^2*z^5 - A*p^4*q^2*z^4 + A*p^4*q^2*z^2 + A*p^4*q^2*z + A*p^4*q^2 -
      A*p^4*z^4 - A*p^4*z^3 - A*p^4*z^2 - A*p^2*q^2*z^4 - A*p^2*q^2*z^3 - A*p^2*q^2*z^2 +
      A*p^2*z^6 + A*p^2*z^5 + A*p^2*z^4 + B*p^12*q^10*z^2 + B*p^12*q^10*z + B*p^12*q^10 -
      B*p^12*q^8*z^2 - B*p^12*q^8*z - B*p^12*q^8 - B*p^10*q^10*z^4 - B*p^10*q^10*z^3 -
      B*p^10*q^10*z^2 + B*p^10*q^4*z^4 + B*p^10*q^4*z^3 + B*p^10*q^4*z^2 + B*p^8*q^8*z^6 +
      B*p^8*q^8*z^5 + B*p^8*q^8*z^4 - B*p^8*q^2*z^6 - B*p^8*q^2*z^5 - B*p^8*q^2*z^4 -
      B*p^6*q^6*z^6 - B*p^6*q^6*z^5 + B*p^6*q^6*z^3 + B*p^6*q^6*z^2 - B*p^6*q^4*z^2 -
      B*p^6*q^4*z - B*p^6*q^4 + B*p^6*q^2*z^2 + B*p^6*q^2*z + B*p^6*q^2 + B*p^6*z^6 + B*p^6*z^5 -
      B*p^6*z^3 - B*p^6*z^2) * hz

set_option maxHeartbeats 800000 in
-- assembling the affine core with the equilaterality criterion re-elaborates large
-- polynomial certificates and needs a higher heartbeat limit
/-- **Parametric Morley theorem.** Under the same hypotheses, the three Morley points
form an equilateral triangle: the three distances coincide. Assembles the affine core
with the equilaterality criterion, taking `ω = z²` (a nontrivial cube root of unity). -/
theorem equilateral_parametric
    (A B C P1 P2 P3 p q z : ℂ)
    (hz : z ^ 2 - z + 1 = 0)
    (hd1 : 1 - p ^ 2 * q ^ 2 ≠ 0)
    (hdC : 1 - p ^ 6 * q ^ 6 ≠ 0)
    (hd2 : p ^ 2 - z ^ 2 ≠ 0)
    (hd3 : p ^ 2 * (q ^ 2 - z ^ 2) ≠ 0)
    (hP1 : (1 - p ^ 2 * q ^ 2) * (P1 - A) = p ^ 2 * (1 - q ^ 2) * (B - A))
    (hC : (1 - p ^ 6 * q ^ 6) * (C - A) = p ^ 6 * (1 - q ^ 6) * (B - A))
    (hP2 : (p ^ 2 - z ^ 2) * (P2 - B) = (p ^ 2 * q ^ 2 - z ^ 2) * (C - B))
    (hP3 : p ^ 2 * (q ^ 2 - z ^ 2) * (P3 - C) = z ^ 2 * (1 - p ^ 2) * (A - C)) :
    dist P1 P2 = dist P2 P3 ∧ dist P2 P3 = dist P3 P1 := by
  have hω3 : (z ^ 2) ^ 3 = 1 := by linear_combination (z ^ 4 + z ^ 3 - z - 1) * hz
  have hω1 : (z ^ 2 : ℂ) ≠ 1 := by
    intro hzz
    have h2 : z = 2 := by linear_combination hzz - hz
    rw [h2] at hzz
    norm_num at hzz
  have hnuc := affine_kernel A B C P1 P2 P3 p q z hz hd1 hdC hd2 hd3 hP1 hC hP2 hP3
  have h' : P1 + z ^ 2 * P2 + (z ^ 2) ^ 2 * P3 = 0 := by linear_combination hnuc
  exact equilateral_of_cube_root_relation P1 P2 P3 (z ^ 2) hω3 hω1 h'

open Complex

/-- **Key denominator lemma.** `e^{iθ} ≠ 1` for real `θ ≠ 0` with `|θ| < 2π`. -/
theorem exp_mul_I_ne_one (θ : ℝ) (h0 : θ ≠ 0) (hlt : |θ| < 2 * Real.pi) :
    exp ((θ : ℂ) * I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn' : (↑θ : ℂ) * I = ((n : ℂ) * (2 * (Real.pi : ℂ))) * I := by
    rw [hn]; ring
  have hc : (↑θ : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) := mul_right_cancel₀ I_ne_zero hn'
  have hr : θ = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hc
  rw [abs_lt] at hlt
  obtain ⟨hlo, hhi⟩ := hlt
  rw [hr] at hlo hhi h0
  have hn1 : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn2 : ((n : ℝ)) < 1 := by nlinarith
  have hnz : n = 0 := by
    have e1 : (-1 : ℤ) < n := by exact_mod_cast hn1
    have e2 : n < (1 : ℤ) := by exact_mod_cast hn2
    omega
  rw [hnz] at h0
  norm_num at h0

/-- **Trigonometric bridge.** For a triangle with angles `α` at `A` and `β` at `B`
(`α, β > 0`, `α + β < π`), the parameters `p = e^{iα/3}`, `q = e^{iβ/3}`, `z = e^{iπ/3}`
satisfy all the hypotheses of the affine core: `z² − z + 1 = 0` and the four
denominator non-vanishing conditions. -/
theorem trig_bridge (α β : ℝ) (p q z : ℂ)
    (hp : p = exp ((↑(α / 3) : ℂ) * I))
    (hq : q = exp ((↑(β / 3) : ℂ) * I))
    (hzd : z = exp ((↑(Real.pi / 3) : ℂ) * I))
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β < Real.pi) :
    z ^ 2 - z + 1 = 0 ∧ 1 - p ^ 2 * q ^ 2 ≠ 0 ∧ 1 - p ^ 6 * q ^ 6 ≠ 0 ∧
    p ^ 2 - z ^ 2 ≠ 0 ∧ p ^ 2 * (q ^ 2 - z ^ 2) ≠ 0 := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hαπ : α < Real.pi := by linarith
  have hβπ : β < Real.pi := by linarith
  -- (0) z² − z + 1 = 0 (via z³ = −1, Im z ≠ 0, and factorization)
  have hz1 : z ^ 2 - z + 1 = 0 := by
    have hz3 : z ^ 3 = -1 := by
      rw [hzd, ← Complex.exp_nat_mul]
      have harg : ((3 : ℕ) : ℂ) * ((↑(Real.pi / 3) : ℂ) * I) = (Real.pi : ℂ) * I := by
        push_cast; ring
      rw [harg, exp_pi_mul_I]
    have himz : z.im = Real.sin (Real.pi / 3) := by rw [hzd]; exact exp_ofReal_mul_I_im _
    have hzim : z.im ≠ 0 := by rw [himz, Real.sin_pi_div_three]; positivity
    have hzne : z + 1 ≠ 0 := by
      intro hc
      have hz' : z = -1 := by linear_combination hc
      rw [hz'] at hzim; simp at hzim
    have hfac : (z + 1) * (z ^ 2 - z + 1) = 0 := by linear_combination hz3
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd h1 hzne
    · exact h2
  -- (1) 1 − p²q² ≠ 0: p²q² = e^{iθ} with θ = 2α/3 + 2β/3 ∈ (0, 2π)
  have h1 : 1 - p ^ 2 * q ^ 2 ≠ 0 := by
    have e : p ^ 2 * q ^ 2 = exp ((↑(2 * α / 3 + 2 * β / 3) : ℂ) * I) := by
      rw [hp, hq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [e]
    refine sub_ne_zero.mpr (Ne.symm (exp_mul_I_ne_one _ (by positivity) ?_))
    rw [abs_of_pos (by positivity)]
    linarith
  -- (2) 1 − p⁶q⁶ ≠ 0: p⁶q⁶ = e^{iθ} with θ = 2α + 2β ∈ (0, 2π)
  have h6 : 1 - p ^ 6 * q ^ 6 ≠ 0 := by
    have e : p ^ 6 * q ^ 6 = exp ((↑(2 * α + 2 * β) : ℂ) * I) := by
      rw [hp, hq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [e]
    refine sub_ne_zero.mpr (Ne.symm (exp_mul_I_ne_one _ (by positivity) ?_))
    rw [abs_of_pos (by positivity)]
    linarith
  -- (3) p² − z² ≠ 0: otherwise e^{iθ} = 1 with θ = 2α/3 − 2π/3 ∈ (−2π, 0)
  have ep2 : p ^ 2 = exp ((↑(2 * α / 3) : ℂ) * I) := by
    rw [hp, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have ez2 : z ^ 2 = exp ((↑(2 * Real.pi / 3) : ℂ) * I) := by
    rw [hzd, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have h2 : p ^ 2 - z ^ 2 ≠ 0 := by
    rw [ep2, ez2]
    intro hc
    rw [sub_eq_zero] at hc
    have hdiv : exp ((↑(2 * α / 3 - 2 * Real.pi / 3) : ℂ) * I) = 1 := by
      have hsub : (↑(2 * α / 3 - 2 * Real.pi / 3) : ℂ) * I
          = (↑(2 * α / 3) : ℂ) * I - (↑(2 * Real.pi / 3) : ℂ) * I := by
        push_cast; ring
      rw [hsub, Complex.exp_sub, hc, div_self (Complex.exp_ne_zero _)]
    have hne : 2 * α / 3 - 2 * Real.pi / 3 ≠ 0 := ne_of_lt (by linarith)
    have habs : |2 * α / 3 - 2 * Real.pi / 3| < 2 * Real.pi := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact exp_mul_I_ne_one _ hne habs hdiv
  -- (4) p² (q² − z²) ≠ 0: p ≠ 0 and (as above) with θ = 2β/3 − 2π/3
  have eq2 : q ^ 2 = exp ((↑(2 * β / 3) : ℂ) * I) := by
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have h3 : p ^ 2 * (q ^ 2 - z ^ 2) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rw [hp]; exact pow_ne_zero 2 (Complex.exp_ne_zero _)
    · rw [eq2, ez2]
      intro hc
      rw [sub_eq_zero] at hc
      have hdiv : exp ((↑(2 * β / 3 - 2 * Real.pi / 3) : ℂ) * I) = 1 := by
        have hsub : (↑(2 * β / 3 - 2 * Real.pi / 3) : ℂ) * I
            = (↑(2 * β / 3) : ℂ) * I - (↑(2 * Real.pi / 3) : ℂ) * I := by
          push_cast; ring
        rw [hsub, Complex.exp_sub, hc, div_self (Complex.exp_ne_zero _)]
      have hne : 2 * β / 3 - 2 * Real.pi / 3 ≠ 0 := ne_of_lt (by linarith)
      have habs : |2 * β / 3 - 2 * Real.pi / 3| < 2 * Real.pi := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact exp_mul_I_ne_one _ hne habs hdiv
  exact ⟨hz1, h1, h6, h2, h3⟩

/-- **Closed forms satisfy the characterizations.** The point `P = X + (n/d) * (Y − X)`
with `d ≠ 0` satisfies the linear equation `d * (P − X) = n * (Y − X)`. -/
theorem intersection_formula (X Y P n d : ℂ) (hd : d ≠ 0)
    (hP : P = X + n / d * (Y - X)) :
    d * (P - X) = n * (Y - X) := by
  rw [hP]
  field_simp
  ring

/-- **Morley's theorem, "from-angles" form.** For a triangle with vertices `A`, `B`
and angles `α` at `A`, `β` at `B` (`0 < α`, `0 < β`, `α + β < π`), with the third
vertex `C` given by the law of sines and the points `P₁, P₂, P₃` where the adjacent
trisectors meet (closed forms in the parameters `p = e^{iα/3}`, `q = e^{iβ/3}`,
`z = e^{iπ/3}`), the triangle `P₁P₂P₃` is equilateral. -/
theorem equilateral_of_angles
    (α β : ℝ) (A B : ℂ)
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β < Real.pi)
    (p q z P1 C P2 P3 : ℂ)
    (hp : p = exp ((↑(α / 3) : ℂ) * I))
    (hq : q = exp ((↑(β / 3) : ℂ) * I))
    (hzd : z = exp ((↑(Real.pi / 3) : ℂ) * I))
    (hP1 : P1 = A + p ^ 2 * (1 - q ^ 2) / (1 - p ^ 2 * q ^ 2) * (B - A))
    (hC : C = A + p ^ 6 * (1 - q ^ 6) / (1 - p ^ 6 * q ^ 6) * (B - A))
    (hP2 : P2 = B + (p ^ 2 * q ^ 2 - z ^ 2) / (p ^ 2 - z ^ 2) * (C - B))
    (hP3 : P3 = C + z ^ 2 * (1 - p ^ 2) / (p ^ 2 * (q ^ 2 - z ^ 2)) * (A - C)) :
    dist P1 P2 = dist P2 P3 ∧ dist P2 P3 = dist P3 P1 := by
  obtain ⟨hz1, h1, h6, h2, h3⟩ := trig_bridge α β p q z hp hq hzd hα hβ hsum
  exact equilateral_parametric A B C P1 P2 P3 p q z hz1 h1 h6 h2 h3
    (intersection_formula A B P1 _ _ h1 hP1)
    (intersection_formula A B C _ _ h6 hC)
    (intersection_formula B C P2 _ _ h2 hP2)
    (intersection_formula C A P3 _ _ h3 hP3)

/-- The open ray starting at `X` with direction `d`. -/
def ray (X d : ℂ) : Set ℂ := {w | ∃ t : ℝ, 0 < t ∧ w = X + (t : ℂ) * d}

/-- The real sine, viewed in `ℂ`, as a rational expression in `p = exp(x * I)`. -/
theorem sin_third_identity (x : ℝ) :
    (Real.sin x : ℂ) = ((exp ((x : ℂ) * I))⁻¹ - exp ((x : ℂ) * I)) * I / 2 := by
  have h2 : 2 * Complex.sin ((x : ℂ)) = (exp (-(x : ℂ) * I) - exp ((x : ℂ) * I)) * I :=
    Complex.two_sin _
  have hneg : exp (-(x : ℂ) * I) = (exp ((x : ℂ) * I))⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  rw [Complex.ofReal_sin]
  rw [hneg] at h2
  linear_combination h2 / 2

/-- **Three-sine identity** in `ℂ`: `sin φ * e^{iθ} + sin θ * e^{−iφ} = sin(θ + φ)`.
Proved entirely in the `exp` world (no addition formulas). -/
theorem sin_mix (θ φ : ℝ) :
    (Real.sin φ : ℂ) * exp ((θ : ℂ) * I) + (Real.sin θ : ℂ) * exp ((↑(-φ) : ℂ) * I)
      = (Real.sin (θ + φ) : ℂ) := by
  have e1 : exp ((↑(θ + φ) : ℂ) * I) = exp ((θ : ℂ) * I) * exp ((φ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have e2 : exp ((↑(-φ) : ℂ) * I) = (exp ((φ : ℂ) * I))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast; ring
  rw [sin_third_identity φ, sin_third_identity θ, sin_third_identity (θ + φ), e1, e2]
  have h1 := Complex.exp_ne_zero ((θ : ℂ) * I)
  have h2 := Complex.exp_ne_zero ((φ : ℂ) * I)
  field_simp
  ring

/-- **Master lemma (ray intersection).** Let `X ≠ Y`, `0 < θ`, `0 < φ`,
`θ + φ < π`. A point `w` belongs to both rays — from `X` with direction
`e^{iθ} * (Y − X)` and from `Y` with direction `e^{−iφ} * (X − Y)` — if and only if
`w` is the point given by the closed form `X + (sin φ / sin(θ + φ)) * e^{iθ} * (Y − X)`.
Existence, uniqueness, and the formula, all in one shot. -/
theorem ray_ray_unique (X Y w : ℂ) (θ φ : ℝ)
    (hXY : X ≠ Y) (hθ : 0 < θ) (hφ : 0 < φ) (hsum : θ + φ < Real.pi) :
    (w ∈ ray X (exp ((θ : ℂ) * I) * (Y - X)) ∧
     w ∈ ray Y (exp ((↑(-φ) : ℂ) * I) * (X - Y)))
    ↔ w = X + (↑(Real.sin φ / Real.sin (θ + φ)) : ℂ) * (exp ((θ : ℂ) * I) * (Y - X)) := by
  have hYX : Y - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hXY)
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hsφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hD : 0 < Real.sin (θ + φ) :=
    Real.sin_pos_of_pos_of_lt_pi (add_pos hθ hφ) hsum
  have hD' : (Real.sin (θ + φ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  -- the key scalar identity, already divided by sin(θ + φ)
  have hE' : (↑(Real.sin φ / Real.sin (θ + φ)) : ℂ) * exp ((θ : ℂ) * I)
      + (↑(Real.sin θ / Real.sin (θ + φ)) : ℂ) * exp ((↑(-φ) : ℂ) * I) = 1 := by
    have expand : (↑(Real.sin φ / Real.sin (θ + φ)) : ℂ) * exp ((θ : ℂ) * I)
        + (↑(Real.sin θ / Real.sin (θ + φ)) : ℂ) * exp ((↑(-φ) : ℂ) * I)
        = ((Real.sin φ : ℂ) * exp ((θ : ℂ) * I)
            + (Real.sin θ : ℂ) * exp ((↑(-φ) : ℂ) * I)) / (Real.sin (θ + φ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_div]
      ring
    rw [expand, sin_mix, div_self hD']
  constructor
  · rintro ⟨⟨t, ht, hw1⟩, ⟨s, hs, hw2⟩⟩
    -- reduction to the scalar equation t * e^{iθ} + s * e^{−iφ} = 1
    have h0 : ((t : ℂ) * exp ((θ : ℂ) * I) + (s : ℂ) * exp ((↑(-φ) : ℂ) * I)) * (Y - X)
        = 1 * (Y - X) := by linear_combination hw2 - hw1
    have hE : (t : ℂ) * exp ((θ : ℂ) * I) + (s : ℂ) * exp ((↑(-φ) : ℂ) * I) = 1 :=
      mul_right_cancel₀ hYX h0
    -- real 2×2 system: real and imaginary parts
    have hEre := congrArg Complex.re hE
    have hEim := congrArg Complex.im hE
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      Complex.one_re, Complex.one_im, Real.cos_neg, Real.sin_neg,
      zero_mul, sub_zero, add_zero, mul_neg] at hEre hEim
    -- the determinant: t * sin(θ + φ) = sin φ
    have key : t * Real.sin (θ + φ) = Real.sin φ := by
      rw [Real.sin_add]
      linear_combination Real.cos φ * hEim + Real.sin φ * hEre
    have ht' : t = Real.sin φ / Real.sin (θ + φ) := by
      rw [eq_div_iff hD.ne']; exact key
    rw [hw1, ht']
  · intro hw
    constructor
    · exact ⟨Real.sin φ / Real.sin (θ + φ), div_pos hsφ hD, hw⟩
    · refine ⟨Real.sin θ / Real.sin (θ + φ), div_pos hsθ hD, ?_⟩
      rw [hw]
      linear_combination (Y - X) * hE'

/-- **Trigonometry-to-algebra link.** The coefficient from the master lemma, in the
`exp` world, is exactly the rational coefficient of the affine core: with `a = e^{iθ}`,
`b = e^{iφ}`, `(sin φ / sin(θ + φ)) * e^{iθ} = a² (1 − b²) / (1 − a² b²)`. This is the
bridge between the ray intersection and the closed forms for the Morley points. -/
theorem rays_meet (θ φ : ℝ)
    (hD : Real.sin (θ + φ) ≠ 0)
    (_hab : 1 - exp ((θ : ℂ) * I) ^ 2 * exp ((φ : ℂ) * I) ^ 2 ≠ 0) :
    (↑(Real.sin φ / Real.sin (θ + φ)) : ℂ) * exp ((θ : ℂ) * I)
      = exp ((θ : ℂ) * I) ^ 2 * (1 - exp ((φ : ℂ) * I) ^ 2)
        / (1 - exp ((θ : ℂ) * I) ^ 2 * exp ((φ : ℂ) * I) ^ 2) := by
  have hD' : (Real.sin (θ + φ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have ha := Complex.exp_ne_zero ((θ : ℂ) * I)
  have hb := Complex.exp_ne_zero ((φ : ℂ) * I)
  have e1 : exp ((↑(θ + φ) : ℂ) * I) = exp ((θ : ℂ) * I) * exp ((φ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [Complex.ofReal_div, sin_third_identity φ, sin_third_identity (θ + φ), e1]
  field_simp

/-- (i-a) `0 < arg z` if `0 < im z`. -/
theorem arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  rcases lt_or_eq_of_le (Complex.arg_nonneg_iff.mpr hz.le) with h | h
  · exact h
  · exfalso
    exact absurd (Complex.arg_eq_zero_iff.mp h.symm).2 hz.ne'

/-- (i-b) `arg z < π` if `0 < im z`. -/
theorem arg_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) : z.arg < Real.pi := by
  rcases lt_or_eq_of_le (Complex.arg_le_pi z) with h | h
  · exact h
  · exfalso
    exact absurd (Complex.arg_eq_pi_iff.mp h).2 hz.ne'

/-- (iv) `arg z⁻¹ = −arg z` if `0 < im z` (the branch `arg = π` is excluded). -/
theorem arg_inv_of_im_pos {z : ℂ} (hz : 0 < z.im) : z⁻¹.arg = -z.arg := by
  rw [Complex.arg_inv]
  rw [if_neg]
  intro h
  exact absurd (Complex.arg_eq_pi_iff.mp h).2 hz.ne'

/-- The product `im (w / v) * normSq v` is the real determinant (signed area). -/
theorem im_div_mul_normSq (w v : ℂ) (hv : v ≠ 0) :
    (w / v).im * Complex.normSq v = v.re * w.im - v.im * w.re := by
  have h : Complex.normSq v ≠ 0 := (Complex.normSq_pos.mpr hv).ne'
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
  field_simp
  ring

/-- (ii) **Cyclic orientation**: positive orientation at one vertex propagates
to the next vertex (the three cyclic determinants are the same signed area). -/
theorem cyclic_orientation (A B C : ℂ) (hBA : B - A ≠ 0) (hCB : C - B ≠ 0)
    (h : 0 < ((C - A) / (B - A)).im) : 0 < ((A - B) / (C - B)).im := by
  have hs1 : 0 < Complex.normSq (B - A) := Complex.normSq_pos.mpr hBA
  have hs2 : 0 < Complex.normSq (C - B) := Complex.normSq_pos.mpr hCB
  have e1 := im_div_mul_normSq (C - A) (B - A) hBA
  have e2 := im_div_mul_normSq (A - B) (C - B) hCB
  -- the two determinants coincide (a pure identity on re/im)
  have echain : (B - A).re * (C - A).im - (B - A).im * (C - A).re
      = (C - B).re * (A - B).im - (C - B).im * (A - B).re := by
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hpos : 0 < ((A - B) / (C - B)).im * Complex.normSq (C - B) := by
    rw [e2, ← echain, ← e1]
    exact mul_pos h hs1
  by_contra hneg
  push Not at hneg
  nlinarith

/-- (iii) **Angle sum**: if the triangle is positively oriented, then
`arg((C−A)/(B−A)) + arg((A−B)/(C−B)) + arg((B−C)/(A−C)) = π`. -/
theorem angle_sum (A B C : ℂ) (hBA : B - A ≠ 0) (hCB : C - B ≠ 0)
    (hAC : A - C ≠ 0) (h1 : 0 < ((C - A) / (B - A)).im) :
    ((C - A) / (B - A)).arg + ((A - B) / (C - B)).arg + ((B - C) / (A - C)).arg
      = Real.pi := by
  have h2 : 0 < ((A - B) / (C - B)).im := cyclic_orientation A B C hBA hCB h1
  have h3 : 0 < ((B - C) / (A - C)).im := cyclic_orientation B C A hCB hAC h2
  set z₁ := (C - A) / (B - A) with hz₁
  set z₂ := (A - B) / (C - B) with hz₂
  set z₃ := (B - C) / (A - C) with hz₃
  have hz1ne : z₁ ≠ 0 := by
    intro hc
    rw [hc] at h1
    simp at h1
  have hz2ne : z₂ ≠ 0 := by
    intro hc
    rw [hc] at h2
    simp at h2
  have hz3ne : z₃ ≠ 0 := by
    intro hc
    rw [hc] at h3
    simp at h3
  -- the product of the three cyclic ratios is −1
  have hprod : z₁ * z₂ * z₃ = -1 := by
    rw [hz₁, hz₂, hz₃]
    field_simp
    ring
  -- in `Real.Angle` the sum is π
  have hang : ((z₁.arg + z₂.arg + z₃.arg : ℝ) : Real.Angle) = ((Real.pi : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add,
        ← Complex.arg_mul_coe_angle hz1ne hz2ne,
        ← Complex.arg_mul_coe_angle (mul_ne_zero hz1ne hz2ne) hz3ne,
        hprod, Complex.arg_neg_one]
  -- each angle in (0, π) ⟹ the real sum is exactly π
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
  obtain ⟨k, hk⟩ := hang
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have b1 : 0 < z₁.arg := arg_pos_of_im_pos h1
  have b2 : 0 < z₂.arg := arg_pos_of_im_pos h2
  have b3 : 0 < z₃.arg := arg_pos_of_im_pos h3
  have u1 : z₁.arg < Real.pi := arg_lt_pi_of_im_pos h1
  have u2 : z₂.arg < Real.pi := arg_lt_pi_of_im_pos h2
  have u3 : z₃.arg < Real.pi := arg_lt_pi_of_im_pos h3
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk2 : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk0 : k = 0 := by
    have e1' : k < (1 : ℤ) := by exact_mod_cast hk1
    have e2' : (-1 : ℤ) < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk
  push_cast at hk
  linarith

/-- (v) **The vertex lies on the ray**: `C` belongs to the ray from `X` with
direction `e^{i * arg((C−X)/(Y−X))} * (Y−X)`. -/
theorem mem_ray_iff_arg (X Y C : ℂ) (hYX : Y - X ≠ 0) (hCX : C - X ≠ 0) :
    C ∈ ray X (exp ((↑(((C - X) / (Y - X)).arg) : ℂ) * I) * (Y - X)) := by
  have hzne : (C - X) / (Y - X) ≠ 0 := div_ne_zero hCX hYX
  refine ⟨‖(C - X) / (Y - X)‖, norm_pos_iff.mpr hzne, ?_⟩
  have hna := Complex.norm_mul_exp_arg_mul_I ((C - X) / (Y - X))
  have hz : (C - X) / (Y - X) * (Y - X) = C - X := div_mul_cancel₀ _ hYX
  linear_combination (-(Y - X)) * hna - hz

/-- (ii) The product of the thirds of a triangle's angles is the 60° rotation:
if `a + b + c = π` then `e^{i * a/3} * e^{i * b/3} * e^{i * c/3} = e^{i * π/3}`. -/
theorem thirds_product (a b c : ℝ) (h : a + b + c = Real.pi) :
    exp ((↑(a / 3) : ℂ) * I) * exp ((↑(b / 3) : ℂ) * I) * exp ((↑(c / 3) : ℂ) * I)
      = exp ((↑(Real.pi / 3) : ℂ) * I) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : (a : ℂ) + (b : ℂ) + (c : ℂ) = (Real.pi : ℂ) := by exact_mod_cast h
  push_cast
  linear_combination (I / 3) * hc

/-- Trisector of the interior angle at `X` of triangle `X Y Z`, adjacent to side
`XY`: the ray from `X` obtained by rotating the direction `Y − X` by one third of
the oriented angle from `XY` to `XZ` (the sign of `arg` encodes the orientation). -/
def trisector (X Y Z : ℂ) : Set ℂ :=
  ray X (exp ((↑(((Z - X) / (Y - X)).arg / 3) : ℂ) * I) * (Y - X))

/-- **Identification of the Morley points.** In a positively oriented triangle,
any point lying on the intersection of the trisectors adjacent to a side is given
by the closed form of the affine core (in `p = e^{iα/3}, q = e^{iβ/3}, z = e^{iπ/3}`),
and the vertex `C` satisfies the law of sines, with `α, β` the angles at `A` and `B`. -/
theorem intersection_unique (A B C P₁ P₂ P₃ : ℂ) (α β γ : ℝ)
    (hα : α = ((C - A) / (B - A)).arg) (hβ : β = ((A - B) / (C - B)).arg)
    (hγ : γ = ((B - C) / (A - C)).arg)
    (horient : 0 < ((C - A) / (B - A)).im)
    (h₁ : P₁ ∈ trisector A B C ∩ trisector B A C)
    (h₂ : P₂ ∈ trisector B C A ∩ trisector C B A)
    (h₃ : P₃ ∈ trisector C A B ∩ trisector A C B) :
    0 < α ∧ 0 < β ∧ α + β < Real.pi ∧
    P₁ = A + exp ((↑(α / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(β / 3) : ℂ) * I) ^ 2) / (1 -
        exp ((↑(α / 3) : ℂ) * I) ^ 2 * exp ((↑(β / 3) : ℂ) * I) ^ 2) * (B - A) ∧
    C = A + exp ((↑(α / 3) : ℂ) * I) ^ 6 * (1 - exp ((↑(β / 3) : ℂ) * I) ^ 6) / (1 -
        exp ((↑(α / 3) : ℂ) * I) ^ 6 * exp ((↑(β / 3) : ℂ) * I) ^ 6) * (B - A) ∧
    P₂ = B + (exp ((↑(α / 3) : ℂ) * I) ^ 2 * exp ((↑(β / 3) : ℂ) * I) ^ 2 - exp ((↑(Real.pi /
        3) : ℂ) * I) ^ 2) / (exp ((↑(α / 3) : ℂ) * I) ^ 2 - exp ((↑(Real.pi / 3) : ℂ) * I) ^ 2) *
        (C - B) ∧
    P₃ = C + exp ((↑(Real.pi / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(α / 3) : ℂ) * I) ^ 2) /
        (exp ((↑(α / 3) : ℂ) * I) ^ 2 * (exp ((↑(β / 3) : ℂ) * I) ^ 2 - exp ((↑(Real.pi /
        3) : ℂ) * I) ^ 2)) * (A - C) := by
  -- non-degeneracies from orientation alone
  have hBA : B - A ≠ 0 := by
    intro hc
    rw [hc, div_zero] at horient
    simp at horient
  have hCA : C - A ≠ 0 := by
    intro hc
    rw [hc, zero_div] at horient
    simp at horient
  have hCB : C - B ≠ 0 := by
    intro hc
    have hCBe : C = B := by linear_combination hc
    rw [hCBe] at horient
    rw [div_self hBA] at horient
    simp at horient
  have hAC : A - C ≠ 0 := by
    intro hc
    apply hCA
    linear_combination -hc
  have hABn : A - B ≠ 0 := by
    intro hc
    apply hBA
    linear_combination -hc
  have hAB : A ≠ B := fun hc => hABn (by rw [hc]; ring)
  have hBC : B ≠ C := fun hc => hCB (by rw [hc]; ring)
  have hCAne : C ≠ A := fun hc => hAC (by rw [hc]; ring)
  -- cyclic orientation and angles in (0, π)
  have h2im : 0 < ((A - B) / (C - B)).im := cyclic_orientation A B C hBA hCB horient
  have h3im : 0 < ((B - C) / (A - C)).im := cyclic_orientation B C A hCB hAC h2im
  have hα0 : 0 < α := by rw [hα]; exact arg_pos_of_im_pos horient
  have hβ0 : 0 < β := by rw [hβ]; exact arg_pos_of_im_pos h2im
  have hγ0 : 0 < γ := by rw [hγ]; exact arg_pos_of_im_pos h3im
  have hsum : α + β + γ = Real.pi := by
    rw [hα, hβ, hγ]
    exact angle_sum A B C hBA hCB hAC horient
  have hαβπ : α + β < Real.pi := by linarith
  have hβγπ : β + γ < Real.pi := by linarith
  have hγαπ : γ + α < Real.pi := by linarith
  -- the trigonometric bridge over the three parameters (nonzero denominators)
  obtain ⟨hzz, hd_pq, hd_p6q6, hd_pz, hd_pqz⟩ :=
    trig_bridge α β (exp ((↑(α / 3) : ℂ) * I)) (exp ((↑(β / 3) : ℂ) * I)) (exp ((↑(Real.pi /
        3) : ℂ) * I)) rfl rfl rfl hα0 hβ0 hαβπ
  obtain ⟨_, hd_qr, _, _, _⟩ :=
    trig_bridge β γ (exp ((↑(β / 3) : ℂ) * I)) (exp ((↑(γ / 3) : ℂ) * I)) (exp ((↑(Real.pi /
        3) : ℂ) * I)) rfl rfl rfl hβ0 hγ0 hβγπ
  obtain ⟨_, hd_rp, _, _, _⟩ :=
    trig_bridge γ α (exp ((↑(γ / 3) : ℂ) * I)) (exp ((↑(α / 3) : ℂ) * I)) (exp ((↑(Real.pi /
        3) : ℂ) * I)) rfl rfl rfl hγ0 hα0 hγαπ
  -- membership → form of the master lemma
  obtain ⟨h11, h12⟩ := h₁
  obtain ⟨h21, h22⟩ := h₂
  obtain ⟨h31, h32⟩ := h₃
  simp only [trisector] at h11 h12 h21 h22 h31 h32
  rw [← hα] at h11
  rw [← hβ] at h21
  rw [← hγ] at h31
  have hargB : ((C - B) / (A - B)).arg = -β := by
    rw [← inv_div, arg_inv_of_im_pos h2im, ← hβ]
  have hargC : ((A - C) / (B - C)).arg = -γ := by
    rw [← inv_div, arg_inv_of_im_pos h3im, ← hγ]
  have hargA : ((B - A) / (C - A)).arg = -α := by
    rw [← inv_div, arg_inv_of_im_pos horient, ← hα]
  rw [hargB, neg_div] at h12
  rw [hargC, neg_div] at h22
  rw [hargA, neg_div] at h32
  -- P₁: master lemma + link, on side AB
  have hP1t := (ray_ray_unique A B P₁ (α / 3) (β / 3) hAB (by linarith) (by linarith)
    (by linarith)).mp ⟨h11, h12⟩
  have hD1 : Real.sin (α / 3 + β / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hrac1 := rays_meet (α / 3) (β / 3) hD1 hd_pq
  have hP1f : P₁ = A + exp ((↑(α / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(β / 3) : ℂ) * I) ^ 2) / (1 -
      exp ((↑(α / 3) : ℂ) * I) ^ 2 * exp ((↑(β / 3) : ℂ) * I) ^ 2) * (B - A) := by
    rw [hP1t, ← mul_assoc, hrac1]
  -- C: the vertex lies on the rays with the full angles → master lemma + link
  have hC1 := mem_ray_iff_arg A B C hBA hCA
  rw [← hα] at hC1
  have hC2 := mem_ray_iff_arg B A C hABn hCB
  rw [hargB] at hC2
  have hCt := (ray_ray_unique A B C α β hAB hα0 hβ0 hαβπ).mp ⟨hC1, hC2⟩
  have hDC : Real.sin (α + β) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) hαβπ).ne'
  have habC : 1 - exp ((↑α : ℂ) * I) ^ 2 * exp ((↑β : ℂ) * I) ^ 2 ≠ 0 := by
    have eab : exp ((↑α : ℂ) * I) ^ 2 * exp ((↑β : ℂ) * I) ^ 2
        = exp ((↑(2 * α + 2 * β) : ℂ) * I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [eab]
    refine sub_ne_zero.mpr (Ne.symm (exp_mul_I_ne_one _ (by positivity) ?_))
    rw [abs_of_pos (by positivity)]
    linarith
  have hracC := rays_meet α β hDC habC
  have hCf : C = A + exp ((↑α : ℂ) * I) ^ 2 * (1 - exp ((↑β : ℂ) * I) ^ 2)
      / (1 - exp ((↑α : ℂ) * I) ^ 2 * exp ((↑β : ℂ) * I) ^ 2) * (B - A) := by
    rw [hCt, ← mul_assoc, hracC]
  have hap2 : exp ((↑α : ℂ) * I) ^ 2 = exp ((↑(α / 3) : ℂ) * I) ^ 6 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have hbq2 : exp ((↑β : ℂ) * I) ^ 2 = exp ((↑(β / 3) : ℂ) * I) ^ 6 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  rw [hap2, hbq2] at hCf
  -- P₂: master lemma + link, on side BC, then eliminate r via p * q * r = z
  have hP2t := (ray_ray_unique B C P₂ (β / 3) (γ / 3) hBC (by linarith) (by linarith)
    (by linarith)).mp ⟨h21, h22⟩
  have hD2 : Real.sin (β / 3 + γ / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hrac2 := rays_meet (β / 3) (γ / 3) hD2 hd_qr
  have hP2f : P₂ = B + exp ((↑(β / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(γ / 3) : ℂ) * I) ^ 2) / (1 -
      exp ((↑(β / 3) : ℂ) * I) ^ 2 * exp ((↑(γ / 3) : ℂ) * I) ^ 2) * (C - B) := by
    rw [hP2t, ← mul_assoc, hrac2]
  have hpqr : exp ((↑(α / 3) : ℂ) * I) * exp ((↑(β / 3) : ℂ) * I) * exp ((↑(γ / 3) : ℂ) * I) =
      exp ((↑(Real.pi / 3) : ℂ) * I) := thirds_product α β γ hsum
  have hz2 : exp ((↑(Real.pi / 3) : ℂ) * I) ^ 2 = exp ((↑(α / 3) : ℂ) * I) ^ 2 * exp ((↑(β /
      3) : ℂ) * I) ^ 2 * exp ((↑(γ / 3) : ℂ) * I) ^ 2 := by
    rw [← hpqr]; ring
  have hkey2 : exp ((↑(β / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(γ / 3) : ℂ) * I) ^ 2) / (1 -
      exp ((↑(β / 3) : ℂ) * I) ^ 2 * exp ((↑(γ / 3) : ℂ) * I) ^ 2)
      = (exp ((↑(α / 3) : ℂ) * I) ^ 2 * exp ((↑(β / 3) : ℂ) * I) ^ 2 - exp ((↑(Real.pi /
          3) : ℂ) * I) ^ 2) / (exp ((↑(α / 3) : ℂ) * I) ^ 2 - exp ((↑(Real.pi / 3) : ℂ) *
          I) ^ 2) := by
    rw [hz2]
    have hd2' : exp ((↑(α / 3) : ℂ) * I) ^ 2 - exp ((↑(α / 3) : ℂ) * I) ^ 2 * exp ((↑(β /
        3) : ℂ) * I) ^ 2 * exp ((↑(γ / 3) : ℂ) * I) ^ 2 ≠ 0 := by
      have e : exp ((↑(α / 3) : ℂ) * I) ^ 2 - exp ((↑(α / 3) : ℂ) * I) ^ 2 * exp ((↑(β /
          3) : ℂ) * I) ^ 2 * exp ((↑(γ / 3) : ℂ) * I) ^ 2
          = exp ((↑(α / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(β / 3) : ℂ) * I) ^ 2 * exp ((↑(γ /
              3) : ℂ) * I) ^ 2) := by ring
      rw [e]
      exact mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _)) hd_qr
    field_simp
  rw [hkey2] at hP2f
  -- P₃: master lemma + link, on side CA, then eliminate r
  have hP3t := (ray_ray_unique C A P₃ (γ / 3) (α / 3) hCAne (by linarith) (by linarith)
    (by linarith)).mp ⟨h31, h32⟩
  have hD3 : Real.sin (γ / 3 + α / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hrac3 := rays_meet (γ / 3) (α / 3) hD3 hd_rp
  have hP3f : P₃ = C + exp ((↑(γ / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(α / 3) : ℂ) * I) ^ 2) / (1 -
      exp ((↑(γ / 3) : ℂ) * I) ^ 2 * exp ((↑(α / 3) : ℂ) * I) ^ 2) * (A - C) := by
    rw [hP3t, ← mul_assoc, hrac3]
  have hkey3 : exp ((↑(γ / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(α / 3) : ℂ) * I) ^ 2) / (1 -
      exp ((↑(γ / 3) : ℂ) * I) ^ 2 * exp ((↑(α / 3) : ℂ) * I) ^ 2)
      = exp ((↑(Real.pi / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(α / 3) : ℂ) * I) ^ 2) / (exp ((↑(α /
          3) : ℂ) * I) ^ 2 * (exp ((↑(β / 3) : ℂ) * I) ^ 2 - exp ((↑(Real.pi / 3) : ℂ) *
          I) ^ 2)) := by
    rw [hz2]
    have hd3' : exp ((↑(α / 3) : ℂ) * I) ^ 2 * (exp ((↑(β / 3) : ℂ) * I) ^ 2 - exp ((↑(α /
        3) : ℂ) * I) ^ 2 * exp ((↑(β / 3) : ℂ) * I) ^ 2 * exp ((↑(γ / 3) : ℂ) * I) ^ 2) ≠ 0 := by
      have e : exp ((↑(α / 3) : ℂ) * I) ^ 2 * (exp ((↑(β / 3) : ℂ) * I) ^ 2 - exp ((↑(α /
          3) : ℂ) * I) ^ 2 * exp ((↑(β / 3) : ℂ) * I) ^ 2 * exp ((↑(γ / 3) : ℂ) * I) ^ 2)
          = exp ((↑(α / 3) : ℂ) * I) ^ 2 * exp ((↑(β / 3) : ℂ) * I) ^ 2 * (1 - exp ((↑(γ /
              3) : ℂ) * I) ^ 2 * exp ((↑(α / 3) : ℂ) * I) ^ 2) := by ring
      rw [e]
      exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))
          (pow_ne_zero 2 (Complex.exp_ne_zero _))) hd_rp
    field_simp
  rw [hkey3] at hP3f
  exact ⟨hα0, hβ0, hαβπ, hP1f, hCf, hP2f, hP3f⟩
/-- **Morley's theorem, oriented branch.** In a positively oriented triangle,
any triple of points at the intersections of the trisectors adjacent to the
three sides forms an equilateral triangle. -/
theorem oriented (A B C P₁ P₂ P₃ : ℂ)
    (horient : 0 < ((C - A) / (B - A)).im)
    (h₁ : P₁ ∈ trisector A B C ∩ trisector B A C)
    (h₂ : P₂ ∈ trisector B C A ∩ trisector C B A)
    (h₃ : P₃ ∈ trisector C A B ∩ trisector A C B) :
    dist P₁ P₂ = dist P₂ P₃ ∧ dist P₂ P₃ = dist P₃ P₁ := by
  obtain ⟨hα0, hβ0, hαβπ, hP1, hC, hP2, hP3⟩ :=
    intersection_unique A B C P₁ P₂ P₃ (((C - A) / (B - A)).arg) (((A - B) / (C - B)).arg)
      (((B - C) / (A - C)).arg) rfl rfl rfl horient h₁ h₂ h₃
  exact equilateral_of_angles (((C - A) / (B - A)).arg) (((A - B) / (C - B)).arg) A B
    hα0 hβ0 hαβπ _ _ _ P₁ C P₂ P₃ rfl rfl rfl hP1 hC hP2 hP3

/-- **Morley's theorem.** In a non-degenerate triangle in the complex plane
(vertices not collinear: `im((C−A)/(B−A)) ≠ 0`), the three points where the
trisectors adjacent to each side meet form an equilateral triangle. The
negatively oriented case reduces to the oriented branch by swapping two
vertices: the six trisectors are the same six sets, and the conclusion
(in `dist`) is symmetric. -/
theorem main_oriented (A B C P₁ P₂ P₃ : ℂ)
    (hnc : ((C - A) / (B - A)).im ≠ 0)
    (h₁ : P₁ ∈ trisector A B C ∩ trisector B A C)
    (h₂ : P₂ ∈ trisector B C A ∩ trisector C B A)
    (h₃ : P₃ ∈ trisector C A B ∩ trisector A C B) :
    dist P₁ P₂ = dist P₂ P₃ ∧ dist P₂ P₃ = dist P₃ P₁ := by
  rcases lt_or_gt_of_ne hnc with hneg | hpos
  · -- negative orientation: apply the positive branch to the triangle (A, C, B)
    have hzne : (C - A) / (B - A) ≠ 0 := by
      intro hc
      rw [hc] at hneg
      simp at hneg
    have hinv : 0 < (((C - A) / (B - A))⁻¹).im := by
      rw [Complex.inv_im]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr hzne)
    have horient' : 0 < ((B - A) / (C - A)).im := by
      rw [← inv_div]
      exact hinv
    obtain ⟨e1, e2⟩ := oriented A C B P₃ P₂ P₁ horient'
      ⟨h₃.2, h₃.1⟩ ⟨h₂.2, h₂.1⟩ ⟨h₁.2, h₁.1⟩
    constructor
    · calc dist P₁ P₂ = dist P₂ P₁ := dist_comm _ _
        _ = dist P₃ P₂ := e1.symm
        _ = dist P₂ P₃ := dist_comm _ _
    · calc dist P₂ P₃ = dist P₃ P₂ := dist_comm _ _
        _ = dist P₂ P₁ := e1
        _ = dist P₁ P₃ := e2
        _ = dist P₃ P₁ := dist_comm _ _
  · exact oriented A B C P₁ P₂ P₃ hpos h₁ h₂ h₃

/-- **Existence and uniqueness (oriented branch)**: in a positively oriented
triangle, the two trisectors adjacent to side `AB` meet at a unique point. -/
theorem existsUnique_oriented (A B C : ℂ)
    (horient : 0 < ((C - A) / (B - A)).im) :
    ∃! P, P ∈ trisector A B C ∩ trisector B A C := by
  have hBA : B - A ≠ 0 := by
    intro hc
    rw [hc, div_zero] at horient
    simp at horient
  have hCA : C - A ≠ 0 := by
    intro hc
    rw [hc, zero_div] at horient
    simp at horient
  have hCB : C - B ≠ 0 := by
    intro hc
    have hCBe : C = B := by linear_combination hc
    rw [hCBe] at horient
    rw [div_self hBA] at horient
    simp at horient
  have hAC : A - C ≠ 0 := by
    intro hc
    apply hCA
    linear_combination -hc
  have hAB : A ≠ B := fun hc => hBA (by rw [hc]; ring)
  have h2im : 0 < ((A - B) / (C - B)).im := cyclic_orientation A B C hBA hCB horient
  have h3im : 0 < ((B - C) / (A - C)).im := cyclic_orientation B C A hCB hAC h2im
  have hα0 : 0 < ((C - A) / (B - A)).arg := arg_pos_of_im_pos horient
  have hβ0 : 0 < ((A - B) / (C - B)).arg := arg_pos_of_im_pos h2im
  have hγ0 : 0 < ((B - C) / (A - C)).arg := arg_pos_of_im_pos h3im
  have hsum : ((C - A) / (B - A)).arg + ((A - B) / (C - B)).arg + ((B - C) / (A - C)).arg
      = Real.pi := angle_sum A B C hBA hCB hAC horient
  have hargB : ((C - B) / (A - B)).arg = -(((A - B) / (C - B)).arg) := by
    rw [← inv_div, arg_inv_of_im_pos h2im]
  have hiff := fun P : ℂ => ray_ray_unique A B P ((((C - A) / (B - A)).arg) / 3)
    ((((A - B) / (C - B)).arg) / 3) hAB (by linarith) (by linarith) (by linarith)
  have hset : ∀ P : ℂ, (P ∈ trisector A B C ∩ trisector B A C) ↔
      (P ∈ ray A (exp ((↑((((C - A) / (B - A)).arg) / 3) : ℂ) * I) * (B - A)) ∧
       P ∈ ray B (exp ((↑(-((((A - B) / (C - B)).arg) / 3)) : ℂ) * I) * (A - B))) := by
    intro P
    simp only [trisector, Set.mem_inter_iff]
    rw [hargB, neg_div]
  exact ⟨A + (↑(Real.sin ((((A - B) / (C - B)).arg) / 3)
      / Real.sin ((((C - A) / (B - A)).arg) / 3 + (((A - B) / (C - B)).arg) / 3)) : ℂ)
      * (exp ((↑((((C - A) / (B - A)).arg) / 3) : ℂ) * I) * (B - A)),
    (hset _).mpr ((hiff _).mpr rfl),
    fun y hy => (hiff y).mp ((hset y).mp hy)⟩

/-- **Existence and uniqueness.** In a non-degenerate triangle, the two
trisectors adjacent to side `AB` meet at a unique point (Morley's theorem
is not vacuous). For the other sides, apply this to the cyclically
permuted triple. -/
theorem existsUnique_of_im (A B C : ℂ) (hnc : ((C - A) / (B - A)).im ≠ 0) :
    ∃! P, P ∈ trisector A B C ∩ trisector B A C := by
  rcases lt_or_gt_of_ne hnc with hneg | hpos
  · -- negative orientation: the triple (B, A, C) has the same side, positively oriented
    have hzne : (C - A) / (B - A) ≠ 0 := by
      intro hc
      rw [hc] at hneg
      simp at hneg
    have hBA : B - A ≠ 0 := by
      intro hc
      rw [hc, div_zero] at hneg
      simp at hneg
    have hCA : C - A ≠ 0 := by
      intro hc
      rw [hc, zero_div] at hneg
      simp at hneg
    have hCB : C - B ≠ 0 := by
      intro hc
      have hCBe : C = B := by linear_combination hc
      rw [hCBe, div_self hBA] at hneg
      simp at hneg
    have hBC : B - C ≠ 0 := by
      intro hc
      apply hCB
      linear_combination -hc
    have hABn : A - B ≠ 0 := by
      intro hc
      apply hBA
      linear_combination -hc
    have h1' : 0 < ((B - A) / (C - A)).im := by
      rw [← inv_div]
      rw [Complex.inv_im]
      exact div_pos (by linarith) (Complex.normSq_pos.mpr hzne)
    have h2im' : 0 < ((A - C) / (B - C)).im :=
      cyclic_orientation A C B hCA hBC h1'
    have h3im' : 0 < ((C - B) / (A - B)).im :=
      cyclic_orientation C B A hBC hABn h2im'
    rw [Set.inter_comm]
    exact existsUnique_oriented B A C h3im'
  · exact existsUnique_oriented A B C hpos

/-- **Non-degeneracy (oriented branch)**: the Morley points on sides `AB` and
`BC` are distinct. If they coincided, the point would lie on two distinct
rays from `B` (angles `−β/3` and `+β/3` relative to the sides): cancelling
the factors gives `t₁ = t₂ * ρ * e^{−iβ/3}` with `t₁, t₂, ρ > 0` real, and
the imaginary part gives `0 = −t₂ * ρ * sin(β/3) < 0`. -/
theorem nondegenerate_oriented (A B C P₁ P₂ : ℂ)
    (horient : 0 < ((C - A) / (B - A)).im)
    (h₁ : P₁ ∈ trisector A B C ∩ trisector B A C)
    (h₂ : P₂ ∈ trisector B C A ∩ trisector C B A) :
    P₁ ≠ P₂ := by
  have hBA : B - A ≠ 0 := by
    intro hc
    rw [hc, div_zero] at horient
    simp at horient
  have hCB : C - B ≠ 0 := by
    intro hc
    have hCBe : C = B := by linear_combination hc
    rw [hCBe, div_self hBA] at horient
    simp at horient
  have hABn : A - B ≠ 0 := by
    intro hc
    apply hBA
    linear_combination -hc
  have h2im : 0 < ((A - B) / (C - B)).im := cyclic_orientation A B C hBA hCB horient
  have hb0 : 0 < ((A - B) / (C - B)).arg := arg_pos_of_im_pos h2im
  have hbpi : ((A - B) / (C - B)).arg < Real.pi := arg_lt_pi_of_im_pos h2im
  have hargB : ((C - B) / (A - B)).arg = -(((A - B) / (C - B)).arg) := by
    rw [← inv_div, arg_inv_of_im_pos h2im]
  intro hP
  obtain ⟨-, h12⟩ := h₁
  obtain ⟨h21, -⟩ := h₂
  simp only [trisector] at h12 h21
  rw [hargB, neg_div] at h12
  obtain ⟨t₁, ht₁, hw₁⟩ := h12
  obtain ⟨t₂, ht₂, hw₂⟩ := h21
  rw [hP] at hw₁
  -- polar form of side C − B relative to A − B
  have hρpos : 0 < ‖(C - B) / (A - B)‖ := norm_pos_iff.mpr (div_ne_zero hCB hABn)
  have hpol0 := Complex.norm_mul_exp_arg_mul_I ((C - B) / (A - B))
  rw [hargB] at hpol0
  have hdiv : (C - B) / (A - B) * (A - B) = C - B := div_mul_cancel₀ _ hABn
  have hCBpol : C - B = ↑‖(C - B) / (A - B)‖
      * exp ((↑(-(((A - B) / (C - B)).arg)) : ℂ) * I) * (A - B) := by
    linear_combination -((A - B) * hpol0) - hdiv
  -- cancellation of (A − B): scalar equation between the two rays from B
  -- (hCBpol is used as an equation: a `rw` would also rewrite the C − B inside arg)
  have hstep : ((↑t₁ : ℂ) * exp ((↑(-((((A - B) / (C - B)).arg) / 3)) : ℂ) * I)) * (A - B)
      = ((↑t₂ : ℂ) * (exp ((↑((((A - B) / (C - B)).arg) / 3) : ℂ) * I)
        * (↑‖(C - B) / (A - B)‖
          * exp ((↑(-(((A - B) / (C - B)).arg)) : ℂ) * I)))) * (A - B) := by
    linear_combination hw₂ - hw₁
      + (↑t₂ : ℂ) * exp ((↑((((A - B) / (C - B)).arg) / 3) : ℂ) * I) * hCBpol
  have hcanc := mul_right_cancel₀ hABn hstep
  -- recombination of the exponentials: t₁ = (t₂ * ρ) * e^{−iβ/3}
  have heA : exp ((↑(-((((A - B) / (C - B)).arg) / 3)) : ℂ) * I)
      * exp ((↑((((A - B) / (C - B)).arg) / 3) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]
    have e0 : (↑(-((((A - B) / (C - B)).arg) / 3)) : ℂ) * I
        + (↑((((A - B) / (C - B)).arg) / 3) : ℂ) * I = 0 := by
      push_cast; ring
    rw [e0, Complex.exp_zero]
  have heB : exp ((↑((((A - B) / (C - B)).arg) / 3) : ℂ) * I)
      * exp ((↑(-(((A - B) / (C - B)).arg)) : ℂ) * I)
      * exp ((↑((((A - B) / (C - B)).arg) / 3) : ℂ) * I)
      = exp ((↑(-((((A - B) / (C - B)).arg) / 3)) : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hfin : (↑t₁ : ℂ) = (↑t₂ : ℂ) * (↑‖(C - B) / (A - B)‖ : ℂ)
      * exp ((↑(-((((A - B) / (C - B)).arg) / 3)) : ℂ) * I) := by
    linear_combination exp ((↑((((A - B) / (C - B)).arg) / 3) : ℂ) * I) * hcanc
      - (↑t₁ : ℂ) * heA + (↑t₂ : ℂ) * (↑‖(C - B) / (A - B)‖ : ℂ) * heB
  -- the imaginary part: 0 = −(t₂ * ρ) * sin(β/3) < 0, a contradiction
  have him := congrArg Complex.im hfin
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.mul_re,
    exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, Real.sin_neg, Real.cos_neg,
    zero_mul, sub_zero, add_zero, mul_zero, mul_neg] at him
  have hs : 0 < Real.sin ((((A - B) / (C - B)).arg) / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hprod : 0 < t₂ * ‖(C - B) / (A - B)‖ * Real.sin ((((A - B) / (C - B)).arg) / 3) := by
    have := mul_pos (mul_pos ht₂ hρpos) hs
    linarith
  nlinarith [him, hprod]

/-- **Non-degeneracy.** Under the same hypotheses as Morley's theorem, the
three points are pairwise distinct: the Morley triangle is a genuine
equilateral triangle, never a single point. -/
theorem nondegenerate_of_im (A B C P₁ P₂ P₃ : ℂ)
    (hnc : ((C - A) / (B - A)).im ≠ 0)
    (h₁ : P₁ ∈ trisector A B C ∩ trisector B A C)
    (h₂ : P₂ ∈ trisector B C A ∩ trisector C B A)
    (h₃ : P₃ ∈ trisector C A B ∩ trisector A C B) :
    P₁ ≠ P₂ ∧ P₂ ≠ P₃ ∧ P₃ ≠ P₁ := by
  obtain ⟨hd1, hd2⟩ := main_oriented A B C P₁ P₂ P₃ hnc h₁ h₂ h₃
  have h12 : P₁ ≠ P₂ := by
    rcases lt_or_gt_of_ne hnc with hneg | hpos
    · -- mirror branch: non-degeneracy on the triple (A, C, B), then via distances
      have hzne : (C - A) / (B - A) ≠ 0 := by
        intro hc
        rw [hc] at hneg
        simp at hneg
      have horient' : 0 < ((B - A) / (C - A)).im := by
        rw [← inv_div]
        rw [Complex.inv_im]
        exact div_pos (by linarith) (Complex.normSq_pos.mpr hzne)
      have hne32 : P₃ ≠ P₂ :=
        nondegenerate_oriented A C B P₃ P₂ horient' ⟨h₃.2, h₃.1⟩ ⟨h₂.2, h₂.1⟩
      have hd : dist P₁ P₂ ≠ 0 := by
        rw [hd1]
        exact dist_ne_zero.mpr hne32.symm
      exact dist_ne_zero.mp hd
    · exact nondegenerate_oriented A B C P₁ P₂ hpos h₁ h₂
  refine ⟨h12, ?_, ?_⟩
  · have hd : dist P₂ P₃ ≠ 0 := by
      rw [← hd1]
      exact dist_ne_zero.mpr h12
    exact dist_ne_zero.mp hd
  · have hd : dist P₃ P₁ ≠ 0 := by
      rw [← hd2, ← hd1]
      exact dist_ne_zero.mpr h12
    exact dist_ne_zero.mp hd

/-- **Bridge to the classical form**: if the three vertices are not collinear
(in mathlib's sense, `Collinear ℝ`), the ratio `(C−A)/(B−A)` is not real.
Contrapositive: a real ratio ⟹ the three points lie on a line. -/
theorem im_ne_zero_of_not_collinear (A B C : ℂ)
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set ℂ)) :
    ((C - A) / (B - A)).im ≠ 0 := by
  intro h0
  apply hnc
  by_cases hBA : B - A = 0
  · -- B = A: only two distinct points, always collinear
    have hB : B = A := by linear_combination hBA
    rw [hB, Set.insert_idem]
    exact collinear_pair ℝ A C
  · -- real ratio: C lies on the line through A in direction B − A
    have hz : (C - A) / (B - A) = ((((C - A) / (B - A)).re : ℝ) : ℂ) := by
      have hri := Complex.re_add_im ((C - A) / (B - A))
      rw [h0] at hri
      simpa using hri.symm
    have hC : C = ((((C - A) / (B - A)).re : ℝ) : ℂ) * (B - A) + A := by
      have hmul : (C - A) / (B - A) * (B - A) = C - A := div_mul_cancel₀ _ hBA
      rw [hz] at hmul
      linear_combination -hmul
    apply (collinear_iff_exists_forall_eq_smul_vadd ({A, B, C} : Set ℂ)).mpr
    refine ⟨A, B - A, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hpA | hpB | hpC
    · exact ⟨0, by rw [hpA]; simp⟩
    · refine ⟨1, ?_⟩
      rw [hpB]
      simp only [vadd_eq_add, Complex.real_smul]
      push_cast
      ring
    · refine ⟨(((C - A) / (B - A)).re : ℝ), ?_⟩
      rw [hpC]
      simp only [vadd_eq_add, Complex.real_smul]
      exact hC

/-- **Morley's theorem, classical form.** In a triangle with non-collinear
vertices, the three points where the trisectors adjacent to each side meet
form an equilateral triangle. -/
theorem of_not_collinear (A B C P₁ P₂ P₃ : ℂ)
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set ℂ))
    (h₁ : P₁ ∈ trisector A B C ∩ trisector B A C)
    (h₂ : P₂ ∈ trisector B C A ∩ trisector C B A)
    (h₃ : P₃ ∈ trisector C A B ∩ trisector A C B) :
    dist P₁ P₂ = dist P₂ P₃ ∧ dist P₂ P₃ = dist P₃ P₁ :=
  main_oriented A B C P₁ P₂ P₃ (im_ne_zero_of_not_collinear A B C hnc) h₁ h₂ h₃

/-- **Existence and uniqueness, classical form.** -/
theorem existsUnique_of_not_collinear (A B C : ℂ)
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set ℂ)) :
    ∃! P, P ∈ trisector A B C ∩ trisector B A C :=
  existsUnique_of_im A B C (im_ne_zero_of_not_collinear A B C hnc)

/-- **Non-degeneracy, classical form.** -/
theorem nondegenerate_of_not_collinear (A B C P₁ P₂ P₃ : ℂ)
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set ℂ))
    (h₁ : P₁ ∈ trisector A B C ∩ trisector B A C)
    (h₂ : P₂ ∈ trisector B C A ∩ trisector C B A)
    (h₃ : P₃ ∈ trisector C A B ∩ trisector A C B) :
    P₁ ≠ P₂ ∧ P₂ ≠ P₃ ∧ P₃ ≠ P₁ :=
  nondegenerate_of_im A B C P₁ P₂ P₃ (im_ne_zero_of_not_collinear A B C hnc) h₁ h₂ h₃

open Complex InnerProductGeometry

/-- **L5 — pointwise angle as `|arg|`.** For `X, Y ≠ A` in `ℂ`:
`∠ X A Y = |arg((X−A)/(Y−A))|`. -/
theorem angle_eq_abs_arg {A X Y : ℂ} (hX : X ≠ A) (hY : Y ≠ A) :
    ∠ X A Y = |((X - A) / (Y - A)).arg| := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  exact Complex.angle_eq_abs_arg (sub_ne_zero.mpr hX) (sub_ne_zero.mpr hY)

/-- **L6 — barycentric coordinates from vertex A.** If `X` lies in the convex
hull of `{A, B, C}`, then `X − A = b * (B−A) + c * (C−A)` with `b, c ≥ 0`,
`b + c ≤ 1`. -/
theorem barycentric_of_mem_hull {A B C X : ℂ}
    (hX : X ∈ convexHull ℝ ({A, B, C} : Set ℂ)) :
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ b + c ≤ 1 ∧
      X - A = (b : ℂ) * (B - A) + (c : ℂ) * (C - A) := by
  rw [convexHull_insert ⟨B, by simp⟩, convexHull_pair, mem_convexJoin] at hX
  obtain ⟨a, ha, y, hy, hXy⟩ := hX
  rw [Set.mem_singleton_iff] at ha
  rw [ha] at hXy
  obtain ⟨u, v, hu, hv, huv, hy_eq⟩ := hy
  obtain ⟨s, t, hs, ht, hst, hX_eq⟩ := hXy
  refine ⟨t * u, t * v, mul_nonneg ht hu, mul_nonneg ht hv, ?_, ?_⟩
  · have htuv : t * u + t * v = t := by rw [← mul_add, huv, mul_one]
    linarith
  · rw [← hX_eq, ← hy_eq]
    simp only [Complex.real_smul]
    have hs1 : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    have hu1 : (u : ℂ) + (v : ℂ) = 1 := by exact_mod_cast huv
    push_cast
    linear_combination A * hs1 + (t : ℂ) * A * hu1

/-- **L7 — THE CRUX: from the unoriented third to the oriented argument.**
If `X` lies in the convex hull of `{A, B, C}`, the angle `∠XAB` is positive
and equals one third of `∠CAB`, then the oriented argument of `X` as seen
from `A` (relative to the direction `B−A`) is exactly one third of that of
`C`: the sign comes from the barycentric coordinates (`im zX = c * im zC`,
`c > 0`). -/
theorem arg_third_of_mem_hull {A B C X : ℂ}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set ℂ))
    (hX : X ∈ convexHull ℝ ({A, B, C} : Set ℂ))
    (hpos : 0 < ∠ X A B)
    (hthird : 3 * ∠ X A B = ∠ C A B) :
    ((X - A) / (B - A)).arg = ((C - A) / (B - A)).arg / 3 := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  -- X ≠ A: otherwise ∠XAB = π/2 and 3 * (π/2) = ∠CAB ≤ π, a contradiction
  have hXA : X ≠ A := by
    intro h
    rw [h] at hthird
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_self,
        angle_zero_left] at hthird
    have hle : ∠ C A B ≤ Real.pi := by
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
      exact angle_le_pi _ _
    linarith
  have hXAd : X - A ≠ 0 := sub_ne_zero.mpr hXA
  -- barycentric coordinates and the form zX = b + c * zC
  obtain ⟨b, c, hb, hc, hbc, hcomb⟩ := barycentric_of_mem_hull hX
  have hzX : (X - A) / (B - A) = (b : ℂ) + (c : ℂ) * ((C - A) / (B - A)) := by
    field_simp
    linear_combination hcomb
  have him : ((X - A) / (B - A)).im = c * ((C - A) / (B - A)).im := by
    rw [hzX]
    simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
  have hzCim : ((C - A) / (B - A)).im ≠ 0 := im_ne_zero_of_not_collinear A B C hnc
  -- the angles as |arg|
  have hangX : ∠ X A B = |((X - A) / (B - A)).arg| :=
    angle_eq_abs_arg hXA (Ne.symm hAB)
  have hangC : ∠ C A B = |((C - A) / (B - A)).arg| :=
    angle_eq_abs_arg (Ne.symm hAC) (Ne.symm hAB)
  -- the transverse coordinate is positive
  have hcpos : 0 < c := by
    rcases lt_or_eq_of_le hc with h | h
    · exact h
    · exfalso
      have hc0 : c = 0 := h.symm
      have hbne : b ≠ 0 := by
        intro hb0
        apply hXAd
        rw [hcomb, hb0, hc0]
        push_cast
        ring
      have hreale : (X - A) / (B - A) = ((b : ℝ) : ℂ) := by
        rw [hzX, hc0]
        push_cast
        ring
      have hargX0 : ((X - A) / (B - A)).arg = 0 := by
        rw [hreale]
        exact Complex.arg_ofReal_of_nonneg hb
      rw [hangX, hargX0] at hpos
      simp at hpos
  -- the two branches on the sign, with matching signs
  rw [hangX, hangC] at hthird
  rcases lt_or_gt_of_ne hzCim with hneg | hposC
  · have hXneg : ((X - A) / (B - A)).arg < 0 := by
      rw [Complex.arg_neg_iff, him]
      exact mul_neg_of_pos_of_neg hcpos hneg
    have hCneg : ((C - A) / (B - A)).arg < 0 := Complex.arg_neg_iff.mpr hneg
    rw [abs_of_neg hXneg, abs_of_neg hCneg] at hthird
    linarith
  · have hXpos : 0 < ((X - A) / (B - A)).arg := by
      apply arg_pos_of_im_pos
      rw [him]
      exact mul_pos hcpos hposC
    have hCpos : 0 < ((C - A) / (B - A)).arg := arg_pos_of_im_pos hposC
    rw [abs_of_pos hXpos, abs_of_pos hCpos] at hthird
    linarith

/-- **Non-degeneracy from the third**: if `3 * ∠XAB = ∠CAB` then `X ≠ A`
(otherwise the degenerate angle would be `π/2` and `3 * π/2 ≤ π`). -/
theorem ne_of_third {A B C X : ℂ} (hthird : 3 * ∠ X A B = ∠ C A B) : X ≠ A := by
  intro h
  rw [h] at hthird
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_self,
      angle_zero_left] at hthird
  have hle : ∠ C A B ≤ Real.pi := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    exact angle_le_pi _ _
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  linarith

/-- **L8 — from the argument to the ray**: if `arg((W−X)/(Y−X)) = arg((Z−X)/(Y−X))/3`
and `W ≠ X`, then `W` lies on the trisector of `X` adjacent to `XY`. -/
theorem mem_trisector_of_arg {X Y Z W : ℂ}
    (hYX : Y - X ≠ 0) (hWX : W - X ≠ 0)
    (harg : ((W - X) / (Y - X)).arg = ((Z - X) / (Y - X)).arg / 3) :
    W ∈ trisector X Y Z := by
  have hzW : (W - X) / (Y - X) ≠ 0 := div_ne_zero hWX hYX
  refine ⟨‖(W - X) / (Y - X)‖, norm_pos_iff.mpr hzW, ?_⟩
  have hna := Complex.norm_mul_exp_arg_mul_I ((W - X) / (Y - X))
  rw [harg] at hna
  have hdiv : (W - X) / (Y - X) * (Y - X) = W - X := div_mul_cancel₀ _ hYX
  linear_combination (-(Y - X)) * hna - hdiv

/-- **L9 — full vertex**: from the benchmark's unoriented hypotheses at a
vertex (three equal angles, one third of the total, points in the hull), the
two points lie on the two oriented trisectors adjacent to sides `XY` and `XZ`. -/
theorem two_trisectors_of_vertex {X Y Z U V : ℂ}
    (hnc : ¬ Collinear ℝ ({X, Y, Z} : Set ℂ))
    (hU : U ∈ convexHull ℝ ({X, Y, Z} : Set ℂ))
    (hV : V ∈ convexHull ℝ ({X, Y, Z} : Set ℂ))
    (hpos : 0 < ∠ Z X V)
    (h₁ : ∠ Z X V = ∠ V X U) (h₂ : ∠ V X U = ∠ U X Y)
    (h₃ : 3 * ∠ U X Y = ∠ Z X Y) :
    U ∈ trisector X Y Z ∧ V ∈ trisector X Z Y := by
  have hXY : X ≠ Y := ne₁₂_of_not_collinear hnc
  have hXZ : X ≠ Z := ne₁₃_of_not_collinear hnc
  have hYX : Y - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hXY)
  have hZX : Z - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hXZ)
  -- non-collinearity of the swapped triple {X, Z, Y}
  have hnc' : ¬ Collinear ℝ ({X, Z, Y} : Set ℂ) := by
    intro hcol
    apply hnc
    have : ({X, Y, Z} : Set ℂ) = ({X, Z, Y} : Set ℂ) := by
      rw [Set.pair_comm Y Z]
    rwa [this]
  have hU' : U ∈ convexHull ℝ ({X, Z, Y} : Set ℂ) := by
    have : ({X, Z, Y} : Set ℂ) = ({X, Y, Z} : Set ℂ) := by
      rw [Set.pair_comm Z Y]
    rwa [this]
  have hV' : V ∈ convexHull ℝ ({X, Z, Y} : Set ℂ) := by
    have : ({X, Z, Y} : Set ℂ) = ({X, Y, Z} : Set ℂ) := by
      rw [Set.pair_comm Z Y]
    rwa [this]
  constructor
  · -- U on the trisector adjacent to XY
    have hposU : 0 < ∠ U X Y := by
      rw [← h₂, ← h₁]; exact hpos
    have hargU := arg_third_of_mem_hull hnc hU hposU h₃
    exact mem_trisector_of_arg hYX (sub_ne_zero.mpr (ne_of_third h₃)) hargU
  · -- V on the trisector adjacent to XZ (swapped triple)
    have hVXZ : ∠ V X Z = ∠ U X Y := by
      rw [EuclideanGeometry.angle_comm]
      rw [h₁, h₂]
    have hposV : 0 < ∠ V X Z := by
      rw [hVXZ, ← h₂, ← h₁]; exact hpos
    have hthirdV : 3 * ∠ V X Z = ∠ Y X Z := by
      rw [hVXZ, h₃, EuclideanGeometry.angle_comm]
    have hargV := arg_third_of_mem_hull hnc' hV' hposV hthirdV
    exact mem_trisector_of_arg hZX (sub_ne_zero.mpr (ne_of_third hthirdV)) hargV

/-- **L10 — the benchmark configuration in `ℂ` implies equal distances.**
The twelve unoriented angle conditions at the three vertices, together with
membership in the convex hull, place the three points at the six
intersections of oriented trisectors; our `of_not_collinear` concludes. -/
theorem config_complex (A B C P Q R : ℂ)
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set ℂ))
    (hP : P ∈ convexHull ℝ ({A, B, C} : Set ℂ))
    (hQ : Q ∈ convexHull ℝ ({A, B, C} : Set ℂ))
    (hR : R ∈ convexHull ℝ ({A, B, C} : Set ℂ))
    (hA1 : 0 < ∠ C A R) (hA2 : ∠ C A R = ∠ R A P) (hA3 : ∠ R A P = ∠ P A B)
    (hA4 : 3 * ∠ P A B = ∠ C A B)
    (hB1 : 0 < ∠ A B P) (hB2 : ∠ A B P = ∠ P B Q) (hB3 : ∠ P B Q = ∠ Q B C)
    (hB4 : 3 * ∠ Q B C = ∠ A B C)
    (hC1 : 0 < ∠ B C Q) (hC2 : ∠ B C Q = ∠ Q C R) (hC3 : ∠ Q C R = ∠ R C A)
    (hC4 : 3 * ∠ R C A = ∠ B C A) :
    dist P Q = dist Q R ∧ dist Q R = dist R P := by
  -- cyclic rotations of the vertex set
  have hrotB : ({B, C, A} : Set ℂ) = ({A, B, C} : Set ℂ) := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hrotC : ({C, A, B} : Set ℂ) = ({A, B, C} : Set ℂ) := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hncB : ¬ Collinear ℝ ({B, C, A} : Set ℂ) := by rwa [hrotB]
  have hncC : ¬ Collinear ℝ ({C, A, B} : Set ℂ) := by rwa [hrotC]
  have hPB : P ∈ convexHull ℝ ({B, C, A} : Set ℂ) := by rwa [hrotB]
  have hQB : Q ∈ convexHull ℝ ({B, C, A} : Set ℂ) := by rwa [hrotB]
  have hQC : Q ∈ convexHull ℝ ({C, A, B} : Set ℂ) := by rwa [hrotC]
  have hRC : R ∈ convexHull ℝ ({C, A, B} : Set ℂ) := by rwa [hrotC]
  -- vertex A: P on the trisector of AB, R on that of AC
  obtain ⟨hPA, hRA⟩ := two_trisectors_of_vertex hnc hP hR hA1 hA2 hA3 hA4
  -- vertex B: Q on the trisector of BC, P on that of BA
  obtain ⟨hQB', hPB'⟩ := two_trisectors_of_vertex hncB hQB hPB hB1 hB2 hB3 hB4
  -- vertex C: R on the trisector of CA, Q on that of CB
  obtain ⟨hRC', hQC'⟩ := two_trisectors_of_vertex hncC hRC hQC hC1 hC2 hC3 hC4
  exact of_not_collinear A B C P Q R hnc ⟨hPA, hPB'⟩ ⟨hQB', hQC'⟩ ⟨hRC', hRA⟩

/-! ### Transport to an abstract Euclidean plane

The development above lives in the concrete plane `ℂ`. Every hypothesis and the
conclusion of Morley's theorem are invariant under linear isometries, so the
theorem transports to an arbitrary two-dimensional real inner product space
along any linear isometry onto `ℂ`; one always exists, via orthonormal bases. -/

section Transport

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Any two-dimensional real inner product space is linearly isometric to `ℂ`. -/
noncomputable def toComplex [Fact (finrank ℝ V = 2)] : V ≃ₗᵢ[ℝ] ℂ :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)).repr.trans
    Complex.orthonormalBasisOneI.repr.symm

variable (φ : V ≃ₗᵢ[ℝ] ℂ)

/-- Linear isometries preserve unoriented angles. -/
theorem map_angle (X Y Z : V) : ∠ (φ X) (φ Y) (φ Z) = ∠ X Y Z :=
  φ.toAffineIsometryEquiv.toAffineIsometry.angle_map X Y Z

/-- Linear isometries preserve membership in the convex hull of three points. -/
theorem map_mem_convexHull {A B C X : V}
    (hX : X ∈ convexHull ℝ ({A, B, C} : Set V)) :
    φ X ∈ convexHull ℝ ({φ A, φ B, φ C} : Set ℂ) := by
  have hlin : IsLinearMap ℝ (φ : V → ℂ) :=
    ⟨fun x y => map_add _ x y, fun c x => map_smul _ c x⟩
  have himage := hlin.image_convexHull ({A, B, C} : Set V)
  have himg := Set.mem_image_of_mem (φ : V → ℂ) hX
  rw [himage] at himg
  have hset : (φ : V → ℂ) '' ({A, B, C} : Set V)
      = ({φ A, φ B, φ C} : Set ℂ) := by
    simp [Set.image_insert_eq]
  rwa [hset] at himg

/-- Linear isometries preserve non-collinearity of three points. -/
theorem map_not_collinear {A B C : V}
    (h : ¬ Collinear ℝ ({A, B, C} : Set V)) :
    ¬ Collinear ℝ ({φ A, φ B, φ C} : Set ℂ) := by
  intro hc
  apply h
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hc ⊢
  obtain ⟨p₀, v, hpv⟩ := hc
  refine ⟨φ.symm p₀, φ.symm v, ?_⟩
  intro p hp
  have himg : φ p ∈ ({φ A, φ B, φ C} : Set ℂ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> simp
  obtain ⟨r, hr⟩ := hpv _ himg
  refine ⟨r, ?_⟩
  apply φ.injective
  rw [hr]
  simp [vadd_eq_add, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]

end Transport

/-- **Morley's trisector theorem** (Theorem 84 on Freek Wiedijk's list of
100 theorems). Let `A`, `B`, `C` be a nondegenerate triangle in a
two-dimensional real inner product space. Suppose `P`, `Q`, `R` lie in the
closed triangle and, at each vertex, the two sides and the two cevians through
the adjacent Morley points cut the interior angle into three positive equal
parts (twelve unoriented-angle conditions in total, four per vertex). Then the
triangle `PQR` is equilateral. -/
theorem morley_theorem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = 2)] (A B C P Q R : V)
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set V))
    (hP : P ∈ convexHull ℝ ({A, B, C} : Set V))
    (hQ : Q ∈ convexHull ℝ ({A, B, C} : Set V))
    (hR : R ∈ convexHull ℝ ({A, B, C} : Set V))
    (hA1 : 0 < ∠ C A R) (hA2 : ∠ C A R = ∠ R A P) (hA3 : ∠ R A P = ∠ P A B)
    (hA4 : 3 * ∠ P A B = ∠ C A B)
    (hB1 : 0 < ∠ A B P) (hB2 : ∠ A B P = ∠ P B Q) (hB3 : ∠ P B Q = ∠ Q B C)
    (hB4 : 3 * ∠ Q B C = ∠ A B C)
    (hC1 : 0 < ∠ B C Q) (hC2 : ∠ B C Q = ∠ Q C R) (hC3 : ∠ Q C R = ∠ R C A)
    (hC4 : 3 * ∠ R C A = ∠ B C A) :
    dist P Q = dist Q R ∧ dist Q R = dist R P := by
  set φ : V ≃ₗᵢ[ℝ] ℂ := toComplex with hφ
  have h' := config_complex (φ A) (φ B) (φ C) (φ P) (φ Q) (φ R)
    (map_not_collinear φ hnc)
    (map_mem_convexHull φ hP) (map_mem_convexHull φ hQ) (map_mem_convexHull φ hR)
    (by rw [map_angle]; exact hA1)
    (by rw [map_angle, map_angle]; exact hA2)
    (by rw [map_angle, map_angle]; exact hA3)
    (by rw [map_angle, map_angle]; exact hA4)
    (by rw [map_angle]; exact hB1)
    (by rw [map_angle, map_angle]; exact hB2)
    (by rw [map_angle, map_angle]; exact hB3)
    (by rw [map_angle, map_angle]; exact hB4)
    (by rw [map_angle]; exact hC1)
    (by rw [map_angle, map_angle]; exact hC2)
    (by rw [map_angle, map_angle]; exact hC3)
    (by rw [map_angle, map_angle]; exact hC4)
  refine ⟨?_, ?_⟩
  · have h1 := h'.1
    rwa [φ.dist_map, φ.dist_map] at h1
  · have h2 := h'.2
    rwa [φ.dist_map, φ.dist_map] at h2

end Morley
