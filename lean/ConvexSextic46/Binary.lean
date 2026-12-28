module

public import ConvexSextic46.Real
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-! Real binary matrix quartics arising from a directional Hessian. Compact Gram base, strict separation, symmetric extension and real atoms. -/

section PartCone
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ConvexSextic46
namespace Binary

abbrev J := Fin 3 × I
abbrev U := J → ℝ
abbrev Dom := ℝ × V
abbrev FunR := Dom → ℝ

def lag (t : ℝ) : Fin 3 → ℝ := ![1-t^2,(t^2+t)/2,(t^2-t)/2]
def feat (y : Dom) (j : J) := lag y.1 j.1 * y.2 j.2
def poly (a : U) : FunR := fun y => a ⬝ᵥ feat y
def sample (j : J) : Dom := (![0,1,-1] j.1, axis j.2)

lemma sample_val (a : U) (j : J) : poly a (sample j) = a j := by
  have he : feat (sample j) = Pi.single j 1 := by
    ext k
    obtain ⟨r,i⟩ := j
    obtain ⟨s,l⟩ := k
    fin_cases r <;> fin_cases s <;>
      by_cases hj : l = i <;> norm_num [feat, sample, lag, axis, Pi.single_apply, hj]
  rw [poly, he, dotProduct_single, mul_one]

lemma poly_add (a b : U) : poly (a+b) = poly a + poly b := by
  ext y; simp [poly, add_dotProduct]
lemma poly_smul (s : ℝ) (a : U) : poly (s • a) = s • poly a := by
  ext y; rw [poly, smul_dotProduct]; rfl

def total : FunR →ₗ[ℝ] ℝ where
  toFun F := ∑ j, F (sample j)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]

def sqsum {κ : Type} [Fintype κ] (B : κ → U) : FunR :=
  fun y => ∑ k, poly (B k) y ^ 2

def cone : Set FunR := Set.range (fun B : J → U => sqsum B)
def base : Set FunR := {F | F ∈ cone ∧ total F ≤ 1}

lemma compress {κ : Type} [Fintype κ] (B : κ → U) : sqsum B ∈ cone := by
  let M : Matrix J J ℝ := Matrix.of fun i j => ∑ k, B k i * B k j
  have hs : M.IsSymm := by
    ext i j
    simp [M, mul_comm]
  have eq (v : U) : ∑ i, ∑ j, M i j * (v i * v j) = ∑ k, (B k ⬝ᵥ v)^2 := by
    simp only [M, Matrix.of_apply, sum_mul]
    simp_rw [show ∀ i : J, ∑ j, ∑ k, B k i * B k j * (v i * v j) =
      ∑ k, ∑ j, B k i * B k j * (v i * v j) from fun _ => sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [dotProduct, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  obtain ⟨C,hC⟩ := ConvexSextic46.Polarization.QT.psd_sq M hs (fun v => by rw [eq]; exact sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨C, ?_⟩
  ext y
  exact (hC (feat y)).symm.trans (eq _)

lemma cone_zero : (0 : FunR) ∈ cone := by
  refine ⟨0, ?_⟩
  ext y
  simp [sqsum, poly]

lemma cone_square (a : U) : poly a * poly a ∈ cone := by
  have h := compress (fun _ : Unit => a)
  have he : sqsum (fun _ : Unit => a) = poly a * poly a := by ext y; simp [sqsum, sq]
  exact he ▸ h

lemma cone_smul {F : FunR} (hf : F ∈ cone) {a : ℝ} (ha : 0 ≤ a) : a • F ∈ cone := by
  obtain ⟨B,rfl⟩ := hf
  refine ⟨fun i => Real.sqrt a • B i, ?_⟩
  ext y
  simp only [sqsum, poly_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ha, mul_sum]

lemma cone_add {F G : FunR} (hf : F ∈ cone) (hg : G ∈ cone) : F+G ∈ cone := by
  obtain ⟨B,rfl⟩ := hf
  obtain ⟨C,rfl⟩ := hg
  have he : sqsum (Sum.elim B C) = sqsum B + sqsum C := by
    ext y; simp [sqsum, Fintype.sum_sum_type]
  rw [← he]
  exact compress _

lemma convex_base : Convex ℝ base := by
  rintro F ⟨hf,hf'⟩ G ⟨hg,hg'⟩ a b ha hb hab
  refine ⟨cone_add (cone_smul hf ha) (cone_smul hg hb), ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hf' ha, mul_le_mul_of_nonneg_left hg' hb]

lemma compact_base : IsCompact base := by
  let S : Set (J → U) := {B | total (sqsum B) ≤ 1}
  have ec : Continuous (fun B : J → U => sqsum B) := by
    unfold sqsum poly dotProduct
    apply continuous_pi
    intro i
    fun_prop
  have hs : IsClosed S := by
    refine isClosed_le (f := fun B : J → U => total (sqsum B)) ?_ continuous_const
    change Continuous fun B : J → U => ∑ j, sqsum B (sample j)
    exact continuous_finsetSum _ fun j _ => (continuous_apply (sample j)).comp ec
  have hb : S ⊆ Metric.closedBall (0 : J → U) 1 := by
    intro B hB
    change ∑ j, ∑ k, poly (B k) (sample j) ^ 2 ≤ 1 at hB
    simp only [sample_val] at hB
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : (B k j)^2 ≤ ∑ l, (B l j)^2 :=
      single_le_sum (f := fun l => (B l j)^2) (fun _ _ => sq_nonneg _) (mem_univ k)
    have h2 := single_le_sum (f := fun i => ∑ l, (B l i)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have he : base = (fun B : J → U => sqsum B) '' S := by
    ext F
    constructor
    · rintro ⟨⟨B,rfl⟩,hB⟩
      exact ⟨B,hB,rfl⟩
    · rintro ⟨B,hB,rfl⟩
      exact ⟨compress B,hB⟩
  rw [he]
  exact ((isCompact_closedBall _ _).of_isClosed_subset hs hb).image ec

def Strict (L : FunR →ₗ[ℝ] ℝ) := ∀ a : U, a ≠ 0 → 0 < L (poly a * poly a)

theorem separate {F : FunR} (hf : F ∉ cone) (hn : ∀ y, 0 ≤ F y) :
    ∃ L : FunR →ₗ[ℝ] ℝ, Strict L ∧ L F < 0 := by
  have h0 : 0 ≤ total F := sum_nonneg (s := univ) fun i _ => hn (sample i)
  let c := total F + 1
  have hc : 0 < c := by unfold c; linarith
  have hg : c⁻¹ • F ∉ base := by
    intro hh
    have he := cone_smul hh.1 hc.le
    rw [smul_inv_smul₀ hc.ne'] at he
    exact hf he
  obtain ⟨f,u,hg',hu⟩ := geometric_hahn_banach_point_closed convex_base compact_base.isClosed hg
  have hh := hu 0 ⟨cone_zero,by simp⟩
  rw [map_zero] at hh
  refine ⟨f.toLinearMap - u • total, ?_, ?_⟩
  · intro a ha
    let G := poly a * poly a
    have ht : 0 < total G := by
      change 0 < ∑ j, poly a (sample j) * poly a (sample j)
      simp only [sample_val]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
      exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ i,mul_self_pos.mpr hi⟩
    have he := hu ((total G)⁻¹ • G) ⟨cone_smul (cone_square a) (inv_pos.mpr ht).le,
      by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']⟩
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ ht] at he
    exact sub_pos.mpr he
  · rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_lt_iff₀ hc] at hg'
    change f F - u * total F < 0
    unfold c at hg'
    nlinarith

end Binary
end ConvexSextic46
end
end PartCone

section PartSpect
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ConvexSextic46
namespace Binary

def coord : FunR := fun x => x.1

/-- A finite-dimensional symmetric extension of multiplication by the parameter.
The separating map acts on *all* functions, so the free high block is already filled. -/
theorem extension {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : FunR →ₗ[ℝ] ℝ) (p : E →ₗ[ℝ] FunR)
    (hl : ∀ a : E, a ≠ 0 → 0 < L (p a * p a)) :
    ∃ (n : ℕ) (l : Fin n → ℝ) (B : Fin n → E → ℝ),
      (∀ a b, L (p a * p b) = ∑ i, B i a * B i b) ∧
      ∀ a b, p b = coord * p a → ∀ i, B i b = l i * B i a := by
  let cd : InnerProductSpace.Core ℝ E := {
    inner := fun a b => L (p a * p b)
    conj_inner_symm := by intro a b; simp [mul_comm]
    re_inner_nonneg := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · exact (hl a ha).le
    add_left := by intro a b c; simp [add_mul]
    smul_left := by intro a b r; simp
    definite := by
      intro a ha
      by_contra hn
      exact (hl a hn).ne' ha }
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore cd.toCore
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hh (x y : E) : ⟪x, y⟫ = L (p x * p y) := rfl
  let b (x : E) : E →ₗ[ℝ] ℝ := {
    toFun := fun y => L (coord * p x * p y)
    map_add' := by intros; simp [mul_add]
    map_smul' := by intros; simp }
  let t (x : E) := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (b x))
  have he (x y : E) : ⟪t x,y⟫ = L (coord * p x * p y) := by
    unfold t
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  let T : E →ₗ[ℝ] E := {
    toFun := t
    map_add' := by
      intro x y
      apply ext_inner_right ℝ
      intro z
      rw [inner_add_left, he, he, he, map_add, mul_add, add_mul, map_add]
    map_smul' := by
      intro a x
      apply ext_inner_right ℝ
      intro y
      change ⟪t (a • x),y⟫ = ⟪a • t x,y⟫
      rw [real_inner_smul_left, he, he, map_smul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] }
  have hT : T.IsSymmetric := by
    intro x y
    change ⟪t x,y⟫ = ⟪x,t y⟫
    rw [real_inner_comm (t y) x, he, he, mul_right_comm]
  let hn : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  let e := hT.eigenvectorBasis hn
  refine ⟨_, hT.eigenvalues hn, fun i x => ⟪e i,x⟫, ?_, ?_⟩
  · intro x y
    rw [← hh, ← e.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm (e i) x]
  · intro x y hy i
    have ht : T x = y := by
      apply ext_inner_right ℝ
      intro z
      change ⟪t x,z⟫ = _
      rw [he, hh y, hy]
    change ⟪e i, y⟫ = _
    rw [← ht, ← hT (e i) x]
    have heig : T (e i) = (hT.eigenvalues hn i) • (e i) := by
      simp [e]
    rw [heig, real_inner_smul_left]

def seed (d : ℕ) (i : I) : U :=
  fun j => (sample j).1 ^ d * (sample j).2 i

lemma seed_eval (i : I) (d : ℕ) (hd : d ≤ 2) (y : Dom) :
    poly (seed d i) y = y.1^d * y.2 i := by
  simp only [poly, dotProduct, Fintype.sum_prod_type, seed, sample, axis, feat,
    Pi.single_apply, mul_ite, ite_mul, zero_mul, mul_zero, mul_one,
    sum_ite_eq, mem_univ, ite_true]
  interval_cases d <;> norm_num [Fin.sum_univ_succ,lag] <;> ring

def moments (L : FunR →ₗ[ℝ] ℝ) {n : ℕ} (Y : Fin n → Dom) :=
  ∀ (i j : I) (d : ℕ), d ≤ 4 →
    L (fun y => y.1 ^ d * y.2 i * y.2 j) = ∑ k, (Y k).1 ^ d * (Y k).2 i * (Y k).2 j

theorem atoms {L : FunR →ₗ[ℝ] ℝ} (hl : Strict L) :
    ∃ (n : ℕ) (Y : Fin n → Dom), moments L Y := by
  let P0 : U →ₗ[ℝ] FunR := {
    toFun := poly
    map_add' := poly_add
    map_smul' := poly_smul }
  obtain ⟨n,l,B,hb,ht⟩ := extension L P0 hl
  have hc (k : Fin n) (i : I) (r : ℕ) (hr : r ≤ 2) :
      B k (seed r i) = l k ^ r * B k (seed 0 i) := by
    induction r with
    | zero => simp
    | succ d ih =>
      have h : P0 (seed (d+1) i) = coord * P0 (seed d i) := by
        ext y
        change poly (seed (d+1) i) y = y.1 * poly (seed d i) y
        rw [seed_eval i _ hr, seed_eval i d (by omega), pow_succ]
        ring
      rw [ht _ _ h, ih (by omega), pow_succ]
      ring
  refine ⟨n,fun k => (l k,fun i => B k (seed 0 i)), ?_⟩
  intro i j d hd
  let r := d / 2
  let s := d - r
  have hr : r ≤ 2 := by unfold r; omega
  have hs : s ≤ 2 := by unfold s r; omega
  have he : d = r + s := by unfold s r; omega
  have hq : (fun y : Dom => y.1 ^ d * y.2 i * y.2 j) = P0 (seed r i) * P0 (seed s j) := by
    ext y
    change _ = poly (seed r i) y * poly (seed s j) y
    rw [seed_eval i _ hr, seed_eval j _ hs, he, pow_add]
    ring
  rw [hq, hb]
  exact sum_congr rfl fun k _ => by rw [hc k i r hr, hc k j s hs, he, pow_add]; ring

end Binary
end ConvexSextic46
end
end PartSpect

section PartLift
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ConvexSextic46
namespace Binary

open MvPolynomial

def err {n : ℕ} (L : FunR →ₗ[ℝ] ℝ) (Y : Fin n → Dom) : FunR →ₗ[ℝ] ℝ where
  toFun F := L F - ∑ i, F (Y i)
  map_add' := by intros; simp [sum_add_distrib]; ring
  map_smul' := by intros; simp [mul_sum, mul_sub]

def aux (u w : V) (q : P) (i j : I) (r : ℕ) : FunR :=
  fun y => eval (plane u w 1 y.1) q * (y.1^r * y.2 i * y.2 j)

lemma exact_dir {n : ℕ} {L : FunR →ₗ[ℝ] ℝ} {Y : Fin n → Dom} (hm : moments L Y)
    (u w : V) (i j : I) (d r : ℕ) (q : P) (hq : q.IsHomogeneous d) (h : d + r ≤ 4) :
    err L Y (aux u w q i j r) = 0 := by
  induction d generalizing q r with
  | zero =>
    change L _ - ∑ k, aux u w q i j r (Y k) = 0
    have hh : aux u w q i j r = constantCoeff q • (fun y : Dom => y.1 ^ r * y.2 i * y.2 j) := by
      ext y; simp [aux, ConvexSextic46.Polarization.hom_zero_eval q hq]
    rw [hh, map_smul, hm i j r (by omega)]
    simp [mul_sum]
  | succ d ih =>
    have he : ((d+1:ℕ):ℝ) • aux u w q i j r =
        ∑ k : I, (u k • aux u w (pderiv k q) i j r +
           w k • aux u w (pderiv k q) i j (r+1)) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, aux, smul_eq_mul]
      rw [← mul_assoc, ConvexSextic46.Polarization.euler_eval q _ hq, sum_mul]
      exact sum_congr rfl fun k _ => by simp only [plane, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv := congrArg (err L Y) he
    rw [map_smul, smul_eq_mul, map_sum] at hv
    apply (mul_eq_zero.mp (hv.trans ?_)).resolve_left (by positivity)
    refine sum_eq_zero fun k _ => ?_
    rw [map_add, map_smul, map_smul, ih r _ hq.pderiv (by omega),
        ih (r+1) _ hq.pderiv (by omega), smul_zero, smul_zero, add_zero]

def slice (p : P) (u w : V) : FunR := fun y => eval (plane u w 1 y.1) (hess p y.2)

theorem slice_cone (p : P) (hp : p.IsHomogeneous 6) (hn : ∀ x v, 0 ≤ eval x (hess p v))
    (u w : V) : slice p u w ∈ cone := by
  by_contra h
  obtain ⟨L,hl,hf⟩ := separate h (fun y => hn _ _)
  obtain ⟨n,Y,hm⟩ := atoms hl
  have ee : slice p u w = ∑ i : I, ∑ j : I, aux u w (pderiv i (pderiv j p)) i j 0 := by
    ext y
    simp only [slice, hess, dir, map_sum, pderiv_C_mul,
      map_mul, eval_C, mul_sum, Finset.sum_apply, aux, pow_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hh : err L Y (slice p u w) = 0 := by
    rw [ee, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [map_sum]
    exact sum_eq_zero fun j _ => exact_dir hm u w i j 4 0 _ hp.pderiv.pderiv (by decide)
  change L (slice p u w) - ∑ i, slice p u w (Y i) = 0 at hh
  exact hf.not_ge ((sub_eq_zero.mp hh).symm ▸
    (show 0 ≤ ∑ i, slice p u w (Y i) from sum_nonneg fun _ _ => hn _ _))

def coeffs (a : U) : Fin 3 → V := ![fun i => a (0,i),
    fun i => (a (1,i) - a (2,i))/2, fun i => (a (1,i)+a (2,i))/2 - a (0,i)]

lemma poly_hom (a : U) (s t : ℝ) (hs : s ≠ 0) (v : V) :
    s^2 * poly a (t/s,v) = bval (coeffs a) s t v := by
  simp only [poly, bval, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    feat, coeffs, lag, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  norm_num
  field_simp
  ring

theorem binary_factor : BinaryFactor := by
  intro p hp hn u w
  obtain ⟨B,he⟩ := slice_cone p hp hn u w
  refine ⟨Fintype.card J,fun k => coeffs (B ((Fintype.equivFin J).symm k)), ?_⟩
  intro s t v
  rw [Equiv.sum_comp (Fintype.equivFin J).symm (fun k => bval (coeffs (B k)) s t v ^ 2)]
  let f : ℝ → ℝ := fun a => eval (plane u w a t) (hess p v)
  let g : ℝ → ℝ := fun a => ∑ k, bval (coeffs (B k)) a t v ^ 2
  have hc : Continuous f := (eval_cont _).comp (show Continuous (fun a => plane u w a t) by
    unfold plane; fun_prop)
  have hd : Continuous g := by unfold g bval; fun_prop
  have hi : Set.EqOn f g ({0}ᶜ : Set ℝ) := by
    intro a ha
    have ha' : a ≠ 0 := ha
    have ee : plane u w a t = a • plane u w 1 (t/a) := by
      simp only [plane, smul_add, one_smul, smul_smul, show a * (t/a) = t from by field_simp]
    have heq : eval (plane u w 1 (t/a)) (hess p v) = ∑ k, poly (B k) (t/a,v) ^ 2 :=
      congrFun he.symm (t/a,v)
    unfold f g
    rw [ee, scale (hess_hom hp v), heq, mul_sum]
    exact sum_congr rfl fun k _ => by rw [← poly_hom _ _ _ ha']; ring
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0:ℝ)) hc hd hi) s

end Binary

end ConvexSextic46
end
end PartLift
