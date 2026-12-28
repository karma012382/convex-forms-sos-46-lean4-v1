module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! Spectral squares and homogeneous polynomial identities. -/
open Finset MvPolynomial
namespace ConvexSextic46.Polarization
/-- Spectral decomposition of a real symmetric matrix in coordinates. -/
lemma spec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    ∃ (l : ι → ℝ) (w : ι → ι → ℝ), (∀ i j, A i j = ∑ a, l a * (w a i * w a j)) ∧
      (∀ i j, ∑ a, w a i * w a j = if i = j then 1 else 0) ∧
      (∀ a c, ∑ i, w a i * w c i = if a = c then 1 else 0) := by
  have hH : A.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have h1 : (hH.eigenvectorUnitary : Matrix ι ι ℝ) * star (hH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have h2 : star (hH.eigenvectorUnitary : Matrix ι ι ℝ) * (hH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_star_mul_self _
  generalize (hH.eigenvectorUnitary : Matrix ι ι ℝ) = U at hs h1 h2
  generalize hH.eigenvalues = l at hs
  refine ⟨l, fun a i => U i a, fun i j => ?_, fun i j => ?_, fun a c => ?_⟩
  · have := congrFun (congrFun hs i) j
    rw [this, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp; ring
  · have := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · have := congrFun (congrFun h2 a) c
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this

namespace QT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma lin_decomp {κ : Type*} [Fintype κ] (A t : ι → ι → ℝ) (α : κ → ℝ) (w : κ → ι → ℝ)
    (hA : ∀ i j, A i j = ∑ a, α a * (w a i * w a j)) :
    ∑ i, ∑ j, A i j * t i j = ∑ a, α a * ∑ i, ∑ j, w a i * w a j * t i j := by
  calc ∑ i, ∑ j, A i j * t i j = ∑ i, ∑ a, ∑ j, α a * (w a i * w a j * t i j) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [hA, sum_mul]
        exact sum_congr rfl fun a _ => by ring
    _ = ∑ a, α a * ∑ i, ∑ j, w a i * w a j * t i j := by
        rw [sum_comm]
        simp only [mul_sum]
omit [DecidableEq ι] in
lemma rank_one (x y : ι → ℝ) : ∑ i, ∑ j, x i * x j * (y i * y j) = (∑ i, x i * y i) ^ 2 := by
  rw [sq, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Spectral square roots of a nonnegative quadratic form. -/
lemma psd_sq (M : Matrix ι ι ℝ) (hM : M.IsSymm)
    (h0 : ∀ v : ι → ℝ, 0 ≤ ∑ p, ∑ q, M p q * (v p * v q)) :
    ∃ B : ι → ι → ℝ, ∀ v : ι → ℝ, ∑ p, ∑ q, M p q * (v p * v q) = ∑ a, (∑ p, B a p * v p) ^ 2 := by
  obtain ⟨l, w, h1, h2, h3⟩ := spec M hM
  have e : ∀ v : ι → ℝ, ∑ p, ∑ q, M p q * (v p * v q) = ∑ a, l a * (∑ p, w a p * v p) ^ 2 := by
    intro v
    rw [lin_decomp M (fun p q => v p * v q) l w h1]
    exact sum_congr rfl fun a _ => by rw [rank_one]
  have hl : ∀ a, 0 ≤ l a := by
    intro a
    have := h0 (w a)
    rw [e] at this
    simpa [h3] using this
  refine ⟨fun a p => Real.sqrt (l a) * w a p, fun v => ?_⟩
  rw [e]
  refine sum_congr rfl fun a _ => ?_
  rw [show ∑ p, Real.sqrt (l a) * w a p * v p = Real.sqrt (l a) * ∑ p, w a p * v p by
    rw [mul_sum]; exact sum_congr rfl fun p _ => by ring, mul_pow, Real.sq_sqrt (hl a)]

end QT

variable {n : ℕ}

lemma euler_eval (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.IsHomogeneous d) (x : Fin n → ℝ) :
    (d : ℝ) * eval x p = ∑ i, x i * eval x (pderiv i p) := by
  have h := congrArg (eval x) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  exact h.symm

lemma hom_zero_eval (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous 0) (x : Fin n → ℝ) :
    eval x p = constantCoeff p := by
  have h := (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp hp.totalDegree_le)
  rw [h]; simp [constantCoeff_eq]

end ConvexSextic46.Polarization
