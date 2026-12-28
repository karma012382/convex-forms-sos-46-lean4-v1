module

public import ConvexSextic46.Preliminaries
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! Real homogeneous sextics. Translation zeros, exact cubature, determinant-one normalization, Hessians and binary sections. -/

section PartBase
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46

abbrev V := Fin 4 → ℝ
abbrev P := MvPolynomial (Fin 4) ℝ
def IsSOS46 (f : P) : Prop :=
  ∃ (m : ℕ) (s : Fin m → P), (∀ i, (s i).IsHomogeneous 3) ∧ f = ∑ i, s i ^ 2

abbrev I := Fin 4
abbrev Mat := Matrix I I ℝ
def Cv (p : P) := ConvexOn ℝ Set.univ (fun x : V => eval x p)
def PD (p : P) := ∀ x : V, x ≠ 0 → 0 < eval x p

lemma scale {p : P} {d : ℕ} (h : p.IsHomogeneous d) (a : ℝ) (x : V) :
    eval (a • x) p = a ^ d * eval x p := by
  induction d generalizing p with
  | zero => rw [ConvexSextic46.Polarization.hom_zero_eval p h, ConvexSextic46.Polarization.hom_zero_eval p h, pow_zero, one_mul]
  | succ d ih =>
    apply mul_left_cancel₀ (show ((d+1:ℕ) : ℝ) ≠ 0 by positivity)
    rw [ConvexSextic46.Polarization.euler_eval p _ h, mul_left_comm _ (a ^ _), ConvexSextic46.Polarization.euler_eval p _ h, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hd : (pderiv i p).IsHomogeneous d := h.pderiv
    rw [ih hd, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

lemma atZero {p : P} (h : p.IsHomogeneous 6) : eval (0 : V) p = 0 := by
  simpa using scale h 0 (0 : V)

lemma nn {p : P} (h : p.IsHomogeneous 6) (hc : Cv p) (x : V) : 0 ≤ eval x p := by
  have hh := hc.2 (Set.mem_univ x) (Set.mem_univ ((-1:ℝ) • x))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e : (1/2:ℝ) • x + (1/2:ℝ) • ((-1:ℝ) • x) = 0 := by module
  simp only [e, atZero h, scale h] at hh
  simp only [smul_eq_mul] at hh
  linarith

lemma eval_cont (p : P) : Continuous (fun x : V => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

def lin (L : V →ₗ[ℝ] V) (i : I) : P := ∑ j : I, C (L (Pi.single j 1) i) * X j

lemma lin_hom (L : V →ₗ[ℝ] V) (i : I) : (lin L i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

lemma lin_eval (L : V →ₗ[ℝ] V) (i : I) (x : V) : eval x (lin L i) = L x i := by
  have e : ∑ j : I, x j • (Pi.single j 1 : V) = x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ j : I, x j • (Pi.single j 1 : V)) i := by
      simp [lin, Finset.sum_apply, mul_comm]
    _ = _ := by rw [e]

def pull (L : V →ₗ[ℝ] V) : P →ₐ[ℝ] P := aeval (lin L)

lemma pull_hom {p : P} {d : ℕ} (h : p.IsHomogeneous d) (L : V →ₗ[ℝ] V) :
    (pull L p).IsHomogeneous d := by
  simpa only [pull, one_mul] using h.aeval _ (lin_hom L)

lemma pull_eval (L : V →ₗ[ℝ] V) (p : P) (x : V) : eval x (pull L p) = eval (L x) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [pull]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul, eval_X]; simp [pull, lin_eval]

lemma pull_cv {p : P} (h : Cv p) (L : V →ₗ[ℝ] V) : Cv (pull L p) := by
  unfold Cv
  simp only [pull_eval]
  exact ConvexOn.comp_linearMap h L

lemma IsSOS46.pullback {p : P} (h : IsSOS46 p) (L : V →ₗ[ℝ] V) :
    IsSOS46 (pull L p) := by
  obtain ⟨m,s,hs,rfl⟩ := h
  exact ⟨m,fun i => pull L (s i),fun i => pull_hom (hs i) L, by simp⟩

theorem recover {p : P} {S : Mat} (hs : S.det = 1)
    (h : IsSOS46 (pull S.vecMulLinear p)) : IsSOS46 p := by
  have h' := h.pullback (S⁻¹).vecMulLinear
  have hu : IsUnit S.det := hs.symm ▸ isUnit_one
  have he : pull (S⁻¹).vecMulLinear (pull S.vecMulLinear p) = p := by
    apply MvPolynomial.funext
    intro x
    rw [pull_eval, pull_eval, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
        Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul S hu, Matrix.vecMul_one]
  rwa [he] at h'

end ConvexSextic46
end
end PartBase

section PartHess
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46

def dir (p : P) (v : V) : P := ∑ i, C (v i) * pderiv i p
def hess (p : P) (v : V) : P := dir (dir p v) v

lemma dir_hom {d : ℕ} {p : P} (hp : p.IsHomogeneous d) (y : V) :
    (dir p y).IsHomogeneous (d-1) :=
  IsHomogeneous.sum _ _ _ fun _ _ => hp.pderiv.C_mul _

lemma hess_hom {p : P} (hp : p.IsHomogeneous 6) (y : V) :
    (hess p y).IsHomogeneous 4 := dir_hom (dir_hom hp y) y

lemma dir_val (p : P) (v x : V) : eval x (dir p v) = ∑ i, v i * eval x (pderiv i p) := by
  simp [dir]

lemma dir_euler {d : ℕ} {p : P} (h : p.IsHomogeneous d) (x : V) :
    eval x (dir p x) = (d : ℝ) * eval x p := (dir_val p x x).trans (ConvexSextic46.Polarization.euler_eval p d h x).symm

theorem hess_radial {p : P} (h : p.IsHomogeneous 6) (x : V) :
    eval x (hess p x) = 30 * eval x p := by
  rw [hess, dir_euler (dir_hom h x), dir_euler h]
  norm_num
  ring

lemma curve_deriv (p : P) (c : ℝ → V) (v : V) (t : ℝ)
    (hc : ∀ i, HasDerivAt (fun a => c a i) (v i) t) :
    HasDerivAt (fun a => eval (c a) p) (eval (c t) (dir p v)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [dir] using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, dir_val, mul_add, sum_add_distrib] at hp hq ⊢
    exact hp.add hq
  | mul_X p i hp =>
    have he : dir (p * X i) v = dir p v * X i + p * C (v i) := by
      simp only [dir, pderiv_mul, pderiv_X, Pi.single_apply, mul_add, sum_add_distrib, sum_mul]
      congr 1
      · exact sum_congr rfl fun j _ => by ring
      · simp [mul_ite, mul_comm]
    simp only [he, map_add, map_mul, eval_C, eval_X]
    exact hp.mul (hc i)

lemma line_deriv (p : P) (x v : V) (t : ℝ) :
    HasDerivAt (fun a : ℝ => eval (x + a • v) p) (eval (x + t • v) (dir p v)) t := by
  apply curve_deriv p (fun a : ℝ => x + a • v) v t
  intro i
  simpa using (((hasDerivAt_id' t).mul_const (v i)).const_add (x i))

theorem hess_psd {p : P} (hc : Cv p) (x v : V) : 0 ≤ eval x (hess p v) := by
  let g : ℝ → ℝ := fun t => eval (x + t • v) p
  have hg : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, ?_⟩
    intro u _ t _ a b ha hb hab
    have he : x + (a • u + b • t) • v = a • (x + u • v) + b • (x + t • v) := by
      conv => lhs; lhs; rw [← one_smul ℝ x, ← hab]
      simp only [smul_eq_mul]
      module
    dsimp [g]
    simp only [smul_eq_mul] at he
    rw [he]
    exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hm : Monotone (deriv g) :=
    monotoneOn_univ.mp (hg.monotoneOn_deriv fun t _ => (line_deriv p x v t).differentiableAt)
  have hd : deriv g = fun t : ℝ => eval (x + t • v) (dir p v) :=
    _root_.funext fun t => (line_deriv p x v t).deriv
  have hk := hm.deriv_nonneg (x := 0)
  rw [hd, (line_deriv (dir p v) x v 0).deriv] at hk
  simpa [hess] using hk

end ConvexSextic46
end
end PartHess

section PartSing
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46

/-- A convex homogeneous sextic is unchanged by translation along any zero. -/
lemma translate_le {p : P} (h : p.IsHomogeneous 6) (hc : Cv p)
    (x u : V) (hu : eval u p = 0) : eval (x+u) p ≤ eval x p := by
  have hb : ∀ t : ℝ, eval (x + t • u) p ≤ 32 * eval x p := by
    intro t
    have hh := hc.2 (Set.mem_univ ((2:ℝ) • x)) (Set.mem_univ ((2*t) • u))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have he : (1/2:ℝ) • ((2:ℝ) • x) + (1/2:ℝ) • ((2*t) • u) = x + t • u := by module
    simp only [he, scale h, hu] at hh
    simp only [smul_eq_mul] at hh
    linarith
  by_contra! hn
  have hp := nn h hc x
  let d := eval (x+u) p - eval x p
  have hd : 0 < d := sub_pos.mpr hn
  let t := 1 + 32 * eval x p / d
  have ht : 1 ≤ t := by unfold t; exact le_add_of_nonneg_right (by positivity)
  have ht' : 0 < t := by linarith
  have hh := hc.2 (Set.mem_univ x) (Set.mem_univ (x + t • u))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)) (inv_nonneg.mpr ht'.le) (by ring)
  have he : (1 - t⁻¹) • x + t⁻¹ • (x + t • u) = x + u := by
    rw [smul_add, inv_smul_smul₀ ht'.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  rw [he] at hh
  simp only [smul_eq_mul] at hh
  have hv := mul_le_mul_of_nonneg_left hh ht'.le
  have haux : t * d = d + 32 * eval x p := by unfold t; field_simp
  have haux' : t * ((1 - t⁻¹) * eval x p + t⁻¹ * eval (x + t • u) p) =
      (t - 1) * eval x p + eval (x + t • u) p := by field_simp
  rw [haux'] at hv
  unfold d at haux hd
  linarith [hb t]

theorem translate_zero {p : P} (h : p.IsHomogeneous 6) (hc : Cv p)
    (x u : V) (hu : eval u p = 0) : eval (x+u) p = eval x p := by
  apply le_antisymm (translate_le h hc x u hu)
  have hm : eval (-u) p = 0 := by rw [← neg_one_smul ℝ u, scale h, hu, mul_zero]
  simpa using translate_le h hc (x+u) (-u) hm

def zeros (p : P) (h : p.IsHomogeneous 6) (hc : Cv p) : Submodule ℝ V where
  carrier := {u | eval u p = 0}
  zero_mem' := atZero h
  add_mem' := fun {x y} hx hy => (translate_zero h hc x y hy).trans hx
  smul_mem' := by
    intro a x hx
    change eval x p = 0 at hx
    change eval (a • x) p = 0
    rw [scale h, hx, mul_zero]

def barrier6 : P := ∑ i : I, (X i) ^ 6

lemma barrier_hom : barrier6.IsHomogeneous 6 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_X_pow _ _

lemma barrier_cv : Cv barrier6 := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [barrier6, map_sum, map_pow, eval_X, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h : ConvexOn ℝ Set.univ fun x : ℝ => x ^ 6 := Even.convexOn_pow (by decide)
  exact h.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab

lemma barrier_pd : PD barrier6 := by
  intro x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  simp only [barrier6, map_sum, map_pow, eval_X]
  exact sum_pos' (fun j _ => by positivity) ⟨i, mem_univ i, by positivity⟩

theorem positive_lift {p : P} (h : p.IsHomogeneous 6) (hc : Cv p) :
    ∃ (q : P) (L : V →ₗ[ℝ] V), q.IsHomogeneous 6 ∧ Cv q ∧ PD q ∧ pull L q = p := by
  let Z := zeros p h hc
  obtain ⟨Y, hy⟩ := Z.exists_isCompl
  let A := Z.projection Y hy
  let B := Y.projection Z hy.symm
  refine ⟨p + pull A barrier6, B, h.add (pull_hom barrier_hom A), ?_, ?_, ?_⟩
  · have hs := ConvexOn.add hc (pull_cv barrier_cv A)
    simpa only [Cv, map_add, Pi.add_def] using hs
  · intro x hx
    rw [map_add, pull_eval]
    by_cases hv : eval x p = 0
    · have he : A x = x := Submodule.projection_apply_of_mem_left hy hv
      rw [he, hv, zero_add]
      exact barrier_pd x hx
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (nn h hc x) (Ne.symm hv))
        (nn barrier_hom barrier_cv _)
  · apply MvPolynomial.funext
    intro x
    have hv : eval (A x) p = 0 := Submodule.projection_apply_mem hy x
    have hz : A (B x) = 0 := Submodule.projection_apply_of_mem_right hy
      (Submodule.projection_apply_mem hy.symm x)
    have he : B x + A x = x := Submodule.projection_add_projection_eq_self hy.symm x
    rw [pull_eval, map_add, pull_eval, hz, atZero barrier_hom, add_zero]
    exact (translate_zero h hc (B x) (A x) hv).symm.trans (congrArg (fun v => eval v p) he)

end ConvexSextic46
end
end PartSing

section PartStat
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46

open Metric

/-- A positive sextic cubature. Divide by 1536 for probability sphere moments. -/
abbrev Node := I ⊕ Fin 20
def other : Fin 20 → V := ![![1, 1, 0, 0],
  ![1, -1, 0, 0],
  ![1, 0, 1, 0],
  ![1, 0, -1, 0],
  ![1, 0, 0, 1],
  ![1, 0, 0, -1],
  ![0, 1, 1, 0],
  ![0, 1, -1, 0],
  ![0, 1, 0, 1],
  ![0, 1, 0, -1],
  ![0, 0, 1, 1],
  ![0, 0, 1, -1],
  ![1, 1, 1, 1],
  ![1, -1, 1, 1],
  ![1, 1, -1, 1],
  ![1, -1, -1, 1],
  ![1, 1, 1, -1],
  ![1, -1, 1, -1],
  ![1, 1, -1, -1],
  ![1, -1, -1, -1]]
def point : Node → V := Sum.elim (fun i => Pi.single i 1) other
def wt : Node → ℝ := Sum.elim (fun _ => 64) (fun i => if i.val < 12 then 8 else 1)

lemma wt_pos (i : Node) : 0 < wt i := by
  rcases i with i | j
  · norm_num [wt]
  · simp only [wt, Sum.elim_inr]; split <;> norm_num

def moment (F : V → ℝ) : ℝ := ∑ i, wt i * F (point i)
def mass (p : P) : ℝ := moment (fun x => eval x p)
def cost (p : P) (S : Mat) : ℝ := mass (pull S.vecMulLinear p)

lemma cost_val (p : P) (S : Mat) :
    cost p S = ∑ i, wt i * eval (Matrix.vecMul (point i) S) p := by
  simp only [cost, mass, moment, pull_eval, Matrix.vecMulLinear_apply]

lemma min_at_identity {p : P} {S : Mat} (hs : S.det = 1)
    (h : ∀ M : Mat, M.det = 1 → cost p S ≤ cost p M) :
    ∀ M : Mat, M.det = 1 → mass (pull S.vecMulLinear p) ≤ cost (pull S.vecMulLinear p) M := by
  intro M hm
  have he : cost (pull S.vecMulLinear p) M = cost p (M*S) := by
    simp only [cost_val, pull_eval, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
  rw [he]
  exact h _ (by rw [Matrix.det_mul, hm, hs, one_mul])

lemma row_bound {p : P} (h : p.IsHomogeneous 6) (hc : Cv p) (S : Mat) (i : I) :
    eval (S i) p ≤ cost p S := by
  rw [cost_val]
  apply le_trans _ (single_le_sum (f := fun k => wt k * eval (Matrix.vecMul (point k) S) p)
    (fun k _ => mul_nonneg (wt_pos k).le (nn h hc _)) (mem_univ (Sum.inl i)))
  simp only [wt, point, Sum.elim_inl, Matrix.single_one_vecMul]
  change eval (S i) p ≤ 64 * eval (S i) p
  linarith [nn h hc (S i)]

lemma coercive {p : P} (h : p.IsHomogeneous 6) (hp : PD p) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : V, μ * ‖x‖ ^ 6 ≤ eval x p := by
  have hne : (Metric.sphere (0 : V) 1).Nonempty :=
    ⟨1, by rw [mem_sphere_zero_iff_norm, norm_one]⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne
    (eval_cont p).continuousOn
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  refine ⟨_, hp x hx', fun y => ?_⟩
  by_cases hy : y = 0
  · subst y; rw [atZero h]; simp
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hm : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hv : eval x p ≤ eval (‖y‖⁻¹ • y) p := hmin hm
  rw [scale h] at hv
  apply (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ ‖y‖ ^ 6)).trans
  exact le_of_eq (by field_simp)

lemma cost_cont (p : P) : Continuous (fun S : I → V => cost p (Matrix.of S)) := by
  simp only [cost_val]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ((eval_cont p).comp ?_)
  simp only [Matrix.vecMul_eq_sum]
  refine continuous_finsetSum _ fun j _ => ?_
  change Continuous fun S : I → V => point i j • S j
  exact (continuous_const (y := point i j)).smul (show Continuous (fun S : I → V => S j) from continuous_apply j)

theorem exists_min {p : P} (h : p.IsHomogeneous 6) (hc : Cv p) (hp : PD p) :
    ∃ S : Mat, S.det = 1 ∧ ∀ M : Mat, M.det = 1 → cost p S ≤ cost p M := by
  obtain ⟨μ, hμ, hlow⟩ := coercive h hp
  have hcd : Continuous fun M : I → V => Matrix.det (Matrix.of M) :=
    Continuous.matrix_det (by exact continuous_id)
  let c := cost p 1
  let K : Set (I → V) := {M | Matrix.det (Matrix.of M) = 1 ∧ cost p (Matrix.of M) ≤ c}
  have hclosed : IsClosed K :=
    (isClosed_eq hcd continuous_const).inter (isClosed_le (cost_cont p) continuous_const)
  have hsub : K ⊆ Metric.closedBall 0 (1 + |c| / μ) := by
    rintro M ⟨-, hM⟩
    rw [mem_closedBall_zero_iff]
    have hR : 0 ≤ 1 + |c| / μ := by positivity
    rw [pi_norm_le_iff_of_nonneg hR]
    intro i
    have h1 := (hlow (M i)).trans ((row_bound h hc (Matrix.of M) i).trans (hM.trans (le_abs_self c)))
    have h2 : ‖M i‖ ^ 6 ≤ |c| / μ := by rw [le_div_iff₀ hμ]; linarith
    by_cases hb : ‖M i‖ ≤ 1
    · exact hb.trans (le_add_of_nonneg_right (by positivity))
    · have h' := le_self_pow₀ (not_le.mp hb).le (show (6:ℕ) ≠ 0 by norm_num)
      linarith
  have hcomp : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := ⟨(1 : Mat), Matrix.det_one, le_rfl⟩
  obtain ⟨S, hS, hmin⟩ := hcomp.exists_isMinOn hne (cost_cont p).continuousOn
  refine ⟨Matrix.of S, hS.1, fun M hM => ?_⟩
  by_cases hb : cost p M ≤ c
  · exact hmin (show M ∈ K from ⟨hM, hb⟩)
  · exact hS.2.trans (not_le.mp hb).le

open Matrix

def score (p : P) (u v : V) : ℝ :=
  moment fun x => (x ⬝ᵥ u) * eval x (dir p v)
def axis (i : I) : V := Pi.single i 1

def Balanced (p : P) : Prop :=
  ∃ r : ℝ, ∀ i j : I, score p (axis i) (axis j) = if i = j then r else 0

def shear (u v : V) (t : ℝ) : Mat := 1 + t • vecMulVec u v

lemma shear_det {u v : V} (ho : v ⬝ᵥ u = 0) (t : ℝ) : (shear u v t).det = 1 := by
  rw [shear, ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, ho, smul_zero, add_zero]

lemma shear_line (u v x : V) (t : ℝ) :
    x ᵥ* shear u v t = x + t • ((x ⬝ᵥ u) • v) := by
  rw [shear, vecMul_add, vecMul_one, vecMul_smul, vecMul_vecMulVec]

lemma score_deriv (p : P) (u v : V) :
    HasDerivAt (fun t : ℝ => cost p (shear u v t)) (score p u v) 0 := by
  simp only [cost_val, score, moment, shear_line]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hd := (line_deriv p (point i) ((point i ⬝ᵥ u) • v) 0).const_mul (wt i)
  simp only [zero_smul, add_zero, dir_val, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum] at hd ⊢
  exact hd

lemma score_zero {p : P} (hm : ∀ M : Mat, M.det = 1 → mass p ≤ cost p M)
    {u v : V} (ho : v ⬝ᵥ u = 0) : score p u v = 0 := by
  have hi : IsMinOn (fun t : ℝ => cost p (shear u v t)) Set.univ 0 := by
    intro t _
    have he : cost p (shear u v 0) = mass p := by
      simp only [cost_val, shear_line, zero_smul, add_zero, mass, moment]
    change cost p (shear u v 0) ≤ cost p (shear u v t)
    rw [he]
    exact hm _ (shear_det ho t)
  exact (hi.isLocalMin (Filter.univ_mem)).hasDerivAt_eq_zero (score_deriv p u v)

lemma score_polar (p : P) (a b : V) : score p (a+b) (a-b) =
    score p a a - score p a b + score p b a - score p b b := by
  have hv : ∀ x, eval x (dir p (a-b)) = eval x (dir p a) - eval x (dir p b) := by
    intro x
    simp only [dir_val, Pi.sub_apply, sub_mul, sum_sub_distrib]
  unfold score moment
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [hv, dotProduct_add]; ring

theorem stationary {p : P} (hm : ∀ M : Mat, M.det = 1 → mass p ≤ cost p M) :
    Balanced p := by
  have h0 : ∀ i j : I, i ≠ j → score p (axis i) (axis j) = 0 := by
    intro i j hij
    apply score_zero hm
    simp [axis, dotProduct_single, hij]
  have h1 : ∀ i j : I, score p (axis i) (axis i) = score p (axis j) (axis j) := by
    intro i j
    by_cases he : i = j
    · rw [he]
    have horth : (axis i - axis j) ⬝ᵥ (axis i + axis j) = 0 := by
      simp [dotProduct_add, axis, dotProduct_single, he, Ne.symm he]
    have heq := score_zero hm horth
    rw [score_polar, h0 i j he, h0 j i (Ne.symm he)] at heq
    linarith
  refine ⟨score p (axis 0) (axis 0), fun i j => ?_⟩
  split_ifs with h
  · subst j; exact h1 i 0
  · exact h0 i j h

theorem balance {p : P} (h : p.IsHomogeneous 6) (hc : Cv p) (hp : PD p) :
    ∃ S : Mat, S.det = 1 ∧ Balanced (pull S.vecMulLinear p) := by
  obtain ⟨S, hS, hm⟩ := exists_min h hc hp
  exact ⟨S, hS, stationary (min_at_identity hS hm)⟩

end ConvexSextic46
end
end PartStat

section PartCub
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
/-- Equality of finite weighted rules on all d-th powers implies equality on the whole
homogeneous piece. No interpolation matrix or surface measure is required. -/
theorem power_test {κ : Type} [Fintype κ] (x : κ → V) (w : κ → ℝ) (d : ℕ)
    (ht : ∀ a : V, ∑ k, w k * (x k ⬝ᵥ a)^d = 0)
    (p : P) (hp : p.IsHomogeneous d) : ∑ k, w k * eval (x k) p = 0 := by
  induction d generalizing w p with
  | zero =>
    have h := ht 0
    simp only [pow_zero, mul_one] at h
    simp only [ConvexSextic46.Polarization.hom_zero_eval p hp, ← sum_mul, h, zero_mul]
  | succ d ih =>
    have hd : ((d+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have ht' (i : I) (a : V) : ∑ k, w k * x k i * (x k ⬝ᵥ a)^d = 0 := by
      have ef : (fun t : ℝ => ∑ k, w k * (x k ⬝ᵥ a + t * x k i)^(d+1)) = fun _ => 0 := by
        ext t
        have hh (k : κ) : x k ⬝ᵥ (a + t • (Pi.single i 1 : V)) = x k ⬝ᵥ a + t * x k i := by
          rw [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
        exact (sum_congr rfl (fun k _ => congrArg (fun z : ℝ => w k * z^(d+1)) (hh k).symm)).trans
          (ht (a + t • Pi.single i 1))
      have hder : HasDerivAt (fun t : ℝ => ∑ k, w k * (x k ⬝ᵥ a + t * x k i)^(d+1))
          (((d+1:ℕ):ℝ) * ∑ k, w k * x k i * (x k ⬝ᵥ a)^d) 0 := by
        rw [mul_sum]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have h := ((((hasDerivAt_id' (0:ℝ)).mul_const (x k i)).const_add (x k ⬝ᵥ a)).pow (d+1)).const_mul (w k)
        simpa only [Nat.add_sub_cancel, zero_mul, mul_zero, add_zero, one_mul, mul_one, Pi.pow_apply,
          mul_comm, mul_left_comm, mul_assoc] using h
      rw [ef] at hder
      exact (mul_eq_zero.mp (hder.unique (hasDerivAt_const (0:ℝ) 0))).resolve_left hd
    apply (mul_eq_zero.mp (show ((d+1:ℕ):ℝ) * (∑ k, w k * eval (x k) p) = 0 from ?_)).resolve_left hd
    rw [mul_sum]
    have ee (k : κ) : ((d+1:ℕ):ℝ) * (w k * eval (x k) p) =
        ∑ i, w k * x k i * eval (x k) (pderiv i p) := by
      rw [mul_left_comm, ConvexSextic46.Polarization.euler_eval p _ hp, mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    simp only [ee]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => ih (fun k => w k * x k i) (ht' i) _ hp.pderiv

open Matrix


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem moment_pow (u : V) : moment (fun x => (x ⬝ᵥ u)^6) = 120 * (u ⬝ᵥ u)^3 := by
  simp only [moment, Fintype.sum_sum_type, point, wt, Sum.elim_inl, Sum.elim_inr, single_dotProduct]
  norm_num [other, dotProduct, Fin.sum_univ_succ]
  ring


theorem eqMean (a b : V) (hh : a ⬝ᵥ a = b ⬝ᵥ b) : moment (fun x => (x ⬝ᵥ a)^6) = moment (fun x => (x ⬝ᵥ b)^6) := by
  rw [moment_pow, moment_pow, hh]
theorem mass_orthogonal {p : P} (hp : p.IsHomogeneous 6) (Q : Mat)
    (hq : ∀ u : V, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ u) :
    mass (pull Q.vecMulLinear p) = mass p := by
  let Xs : Node ⊕ Node → V := Sum.elim (fun i => point i ᵥ* Q) point
  let Ws : Node ⊕ Node → ℝ := Sum.elim wt (fun i => -wt i)
  have ht (a : V) : ∑ k, Ws k * (Xs k ⬝ᵥ a)^6 = 0 := by
    simp only [Xs, Ws, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib,
      ← dotProduct_mulVec]
    rw [← sub_eq_add_neg, sub_eq_zero]
    simpa only [moment, Fintype.sum_sum_type] using eqMean (Q *ᵥ a) a (hq a)
  have hh := power_test Xs Ws 6 ht p hp
  simp only [Xs, Ws, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib,
    ← sub_eq_add_neg] at hh
  simp only [mass, moment, pull_eval, Matrix.vecMulLinear_apply, Fintype.sum_sum_type]
  exact sub_eq_zero.mp hh

end ConvexSextic46
end
end PartCub

section PartBridge
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46

lemma IsSOS46.zero : IsSOS46 0 :=
  ⟨0, fun _ => 0, fun _ => isHomogeneous_zero _ _ _, by simp⟩

lemma IsSOS46.of_squares {κ : Type} [Fintype κ] (s : κ → P) (h : ∀ k, (s k).IsHomogeneous 3) :
    IsSOS46 (∑ k, s k ^ 2) :=
  ⟨Fintype.card κ, fun i => s ((Fintype.equivFin κ).symm i), fun _ => h _,
    (Equiv.sum_comp (Fintype.equivFin κ).symm (fun k => s k ^ 2)).symm⟩

lemma IsSOS46.add {p q : P} (h : IsSOS46 p) (g : IsSOS46 q) : IsSOS46 (p+q) := by
  obtain ⟨m,s,hs,rfl⟩ := h
  obtain ⟨n,t,ht,rfl⟩ := g
  have e := of_squares (Sum.elim s t) (by rintro (i|j); exact hs i; exact ht j)
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using e

lemma IsSOS46.sum {κ : Type} (U : Finset κ) (s : κ → P) (h : ∀ k, IsSOS46 (s k)) :
    IsSOS46 (∑ k ∈ U, s k) := by
  classical
  induction U using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i u hi ih => rw [sum_insert hi]; exact (h i).add ih

lemma IsSOS46.scale_nonneg {p : P} (h : IsSOS46 p) {a : ℝ} (ha : 0 ≤ a) :
    IsSOS46 (C a * p) := by
  obtain ⟨m,s,hs,rfl⟩ := h
  refine ⟨m, fun i => C (Real.sqrt a) * s i, fun i => (hs i).C_mul _, ?_⟩
  simp only [mul_pow, ← map_pow, Real.sq_sqrt ha, mul_sum]

def rad : P := ∑ i : I, X i ^ 2

lemma radial_sos : IsSOS46 (rad ^ 3) := by
  have hh := IsSOS46.of_squares (fun k : I × I × I => (X k.1 * X k.2.1 * X k.2.2 : P))
    (fun k => ((isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _)).mul (isHomogeneous_X ℝ _))
  simp only [Fintype.sum_prod_type, mul_pow, mul_assoc, ← mul_sum, ← sum_mul] at hh
  rw [show rad ^ 3 = (∑ i : I, (X i : P) ^ 2) * ((∑ i : I, (X i : P)^2) *
    (∑ i : I, (X i : P)^2)) from by unfold rad; ring]
  exact hh

lemma mass_nonneg {p : P} (h : p.IsHomogeneous 6) (hc : Cv p) : 0 ≤ mass p :=
  sum_nonneg (s := univ) fun i _ => mul_nonneg (wt_pos i).le (nn h hc (point i))

def corrected (p : P) : P :=
  C (73131075:ℝ) * p - C (784112 * (mass p / 1536)) * rad^3

lemma undo {p : P} (h : p.IsHomogeneous 6) (hc : Cv p)
    (hs : IsSOS46 (corrected p)) : IsSOS46 p := by
  have h0 := mass_nonneg h hc
  have hh := hs.add (radial_sos.scale_nonneg
    (by positivity : 0 ≤ 784112 * (mass p / 1536)))
  unfold corrected at hh
  rw [sub_add_cancel] at hh
  have ht := hh.scale_nonneg (by norm_num : (0:ℝ) ≤ (73131075:ℝ)⁻¹)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (73131075:ℝ) ≠ 0),
    map_one, one_mul] at ht

theorem reduction (core : ∀ p : P, p.IsHomogeneous 6 → Balanced p →
    (∀ x v : V, 0 ≤ eval x (hess p v)) → IsSOS46 (corrected p))
    (f : P) (hf : f.IsHomogeneous 6) (hc : ConvexOn ℝ Set.univ fun x : V => eval x f) :
    IsSOS46 f := by
  obtain ⟨q, L, hq, cq, hpd, hL⟩ := positive_lift hf hc
  obtain ⟨S, hS, hb⟩ := balance hq cq hpd
  have hu := pull_hom hq S.vecMulLinear
  have hv := pull_cv cq S.vecMulLinear
  have hs := core _ hu hb (hess_psd hv)
  rw [← hL]
  exact (recover hS (undo hu hv hs)).pullback L

/-- Restriction of the directional Hessian to a real two-plane. -/
def bval (A : Fin 3 → V) (s t : ℝ) (v : V) : ℝ :=
  s^2 * (A 0 ⬝ᵥ v) + s*t * (A 1 ⬝ᵥ v) + t^2 * (A 2 ⬝ᵥ v)

def plane (u w : V) (s t : ℝ) := s • u + t • w

def BinaryFactor : Prop :=
  ∀ (p : P), p.IsHomogeneous 6 → (∀ x v, 0 ≤ eval x (hess p v)) →
  ∀ u w : V, ∃ (n : ℕ) (A : Fin n → Fin 3 → V), ∀ (s t : ℝ) (v : V),
    eval (plane u w s t) (hess p v) = ∑ i, bval (A i) s t v ^ 2

end ConvexSextic46
end
end PartBridge
