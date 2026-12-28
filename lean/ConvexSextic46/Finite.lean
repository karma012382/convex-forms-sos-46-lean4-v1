module

public import ConvexSextic46.Binary

@[expose] public section

/-! Linearity and the response on sixth powers. -/

section PartFinite
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46

def twist (L : P →ₗ[ℝ] ℝ) (p : P) : P →ₗ[ℝ] ℝ where
  toFun q := L (p*q)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

lemma twist_eval (L : P →ₗ[ℝ] ℝ) (p q : P) : twist L p q = L (p*q) := rfl

lemma power_slope (g r : P) (L : P →ₗ[ℝ] ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => L ((g + C t * r)^n))
      ((n:ℝ) * L (r * g^(n-1))) 0 := by
  induction n generalizing L with
  | zero => simp; exact hasDerivAt_const _ _
  | succ n ih =>
    have he (t : ℝ) : L ((g+C t*r)^(n+1)) = twist L g ((g+C t*r)^n)
        + t * twist L r ((g+C t*r)^n) := by
      rw [pow_succ', add_mul, map_add, mul_assoc, C_mul' (a := t) (p := r * _), map_smul]
      rfl
    simp_rw [he]
    have hh := (ih (twist L g)).add ((hasDerivAt_id' (0:ℝ)).mul (ih (twist L r)))
    simp only [twist_eval, map_zero, zero_mul, add_zero, one_mul, zero_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel] at hh ⊢
    convert hh using 1
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, show g * (r * g ^ n) = r * g ^ (n+1) from by ring]
      ring

/-- Linear tests on pure powers suffice. No topology on the polynomial ring is used. -/
theorem powers_span (L : P →ₗ[ℝ] ℝ) (n : ℕ) (h : ∀ g : P, g.IsHomogeneous 1 → L (g^n) = 0)
    (p : P) (hp : p.IsHomogeneous n) : L p = 0 := by
  induction n generalizing L p with
  | zero =>
    have h1 := h (X 0) (isHomogeneous_X _ _)
    rw [pow_zero] at h1
    have he : p = C (constantCoeff p) * 1 := by
      apply MvPolynomial.funext; intro x
      rw [ConvexSextic46.Polarization.hom_zero_eval p hp, mul_one, eval_C]
    rw [he, C_mul', map_smul, h1, smul_zero]
  | succ n ih =>
    have ht (i : I) (g : P) (hg : g.IsHomogeneous 1) : twist L (X i) (g^n) = 0 := by
      have hd := power_slope g (X i) L (n+1)
      have hf : (fun t : ℝ => L ((g + C t * X i)^(n+1))) = fun _ => 0 :=
        _root_.funext fun t => h _ (hg.add (isHomogeneous_C_mul_X _ _))
      rw [hf] at hd
      exact (mul_eq_zero.mp (hd.unique (hasDerivAt_const (0:ℝ) 0))).resolve_left (by positivity)
    have hs := congrArg L hp.sum_X_mul_pderiv
    rw [map_sum, map_nsmul, nsmul_eq_mul] at hs
    apply (mul_eq_zero.mp (hs.symm.trans ?_)).resolve_left (by positivity)
    exact sum_eq_zero fun i _ => ih (twist L (X i)) (ht i) _ hp.pderiv

def form (u : V) : P := ∑ i, C (u i) * X i

lemma form_eval (u x : V) : eval x (form u) = x ⬝ᵥ u := by simp [form, dotProduct, mul_comm]

lemma form_exists (g : P) (hg : g.IsHomogeneous 1) : ∃ u, g = form u := by
  refine ⟨fun i => constantCoeff (pderiv i g), ?_⟩
  apply MvPolynomial.funext
  intro x
  have hh := ConvexSextic46.Polarization.euler_eval g 1 hg x
  rw [Nat.cast_one, one_mul] at hh
  rw [hh, form_eval, dotProduct]
  exact sum_congr rfl fun _ _ => by rw [ConvexSextic46.Polarization.hom_zero_eval _ hg.pderiv]

lemma form_dir (u v x : V) (n : ℕ) : eval x (dir (form u ^ n) v) =
    (n:ℝ) * (x ⬝ᵥ u)^(n-1) * (v ⬝ᵥ u) := by
  have h1 (i : I) : pderiv i (form u) = C (u i) := by
    simp [form, pderiv_X, Pi.single_apply]
  rw [dir_val]
  simp only [pderiv_pow, h1, map_mul, map_pow, form_eval, eval_C, map_natCast]
  rw [show v ⬝ᵥ u = ∑ i, v i * u i from rfl, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem pure_hessian (u v x : V) : eval x (hess (form u ^ 6) v) =
    30 * (x ⬝ᵥ u)^4 * (v ⬝ᵥ u)^2 := by
  have he : dir (form u ^ 6) v = C (6*(v ⬝ᵥ u)) * form u ^ 5 := by
    apply MvPolynomial.funext
    intro y
    rw [form_dir, map_mul, eval_C, map_pow, form_eval]; norm_num; ring
  have hd (c : ℝ) (p : P) : dir (C c * p) v = C c * dir p v := by
    simp only [dir, pderiv_C_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hess, he, hd, map_mul, eval_C, form_dir]
  norm_num
  ring

lemma score_xx (p : P) (x : V) : score p x x =
    ∑ i, ∑ j, x i * x j * score p (axis i) (axis j) := by
  have he (z : V) : (z ⬝ᵥ x) * eval z (dir p x) =
      ∑ i, ∑ j, x i * x j * ((z ⬝ᵥ axis i) * eval z (dir p (axis j))) := by
    simp only [dir_val, dotProduct, axis, Pi.single_apply, ite_mul, mul_ite, zero_mul,
      mul_zero, one_mul, mul_one, sum_ite_eq', mem_univ, ite_true, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold score moment
  simp only [he, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma balanced_score {p : P} (hp : p.IsHomogeneous 6) (hb : Balanced p) (x : V) :
    score p x x = 3/2 * mass p * (x ⬝ᵥ x) := by
  obtain ⟨r,hr⟩ := hb
  have he : ∑ i, score p (axis i) (axis i) = 6 * mass p := by
    simp only [score, mass, moment, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [axis, dotProduct_single, mul_one, dir_val, Pi.single_apply, ite_mul,
      zero_mul, one_mul, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
    rw [← ConvexSextic46.Polarization.euler_eval p _ hp]
    norm_num; ring
  simp [hr,I] at he
  rw [score_xx, dotProduct]
  simp only [hr, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
  linear_combination (∑ i, x i * x i) / 4 * he

lemma pure_score (u x : V) : score (form u ^ 6) x x =
    720 * (u ⬝ᵥ u)^2 * (x ⬝ᵥ u)^2 := by
  have h (t : ℝ) : (∑ i, wt i * (point i ⬝ᵥ u + t * (point i ⬝ᵥ x))^6) =
      120 * ((u ⬝ᵥ u) + t * (2 * (x ⬝ᵥ u)) + t^2 * (x ⬝ᵥ x))^3 := by
    have he (z : V) : z ⬝ᵥ (u + t • x) = z ⬝ᵥ u + t * (z ⬝ᵥ x) := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hd : (u+t • x) ⬝ᵥ (u+t • x) = (u ⬝ᵥ u) + t * (2 * (x ⬝ᵥ u)) + t^2 * (x ⬝ᵥ x) := by
      rw [he, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_comm u x, smul_eq_mul, smul_eq_mul]
      ring
    have hq := moment_pow (u+t • x)
    rw [hd] at hq
    simpa only [moment, he] using hq
  have h1 : HasDerivAt (fun t : ℝ => ∑ i, wt i * (point i ⬝ᵥ u + t * (point i ⬝ᵥ x))^6)
      (∑ i, wt i * (6 * (point i ⬝ᵥ u)^5 * (point i ⬝ᵥ x))) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (point i ⬝ᵥ x)).const_add
      (point i ⬝ᵥ u)).pow 6).const_mul (wt i)
  rw [_root_.funext h] at h1
  have h2 := (((((hasDerivAt_id' (0:ℝ)).mul_const (2 * (x ⬝ᵥ u))).const_add
      (u ⬝ᵥ u)).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const (x ⬝ᵥ x))).pow 3).const_mul 120
  have hh := h1.unique h2
  norm_num at hh
  calc
    _ = (∑ i, wt i * (6 * (point i ⬝ᵥ u)^5 * (point i ⬝ᵥ x))) * (x ⬝ᵥ u) := by
      simp only [score, moment, form_dir, sum_mul]
      exact sum_congr rfl fun i _ => by norm_num; ring
    _ = _ := by rw [Fintype.sum_sum_type, hh]; ring

def probe (p : P) (x : V) : ℝ :=
  64 * eval x (corrected p) -
    (176566804 / 180) * (x ⬝ᵥ x)^2 * (score p x x - (3/2) * mass p * (x ⬝ᵥ x))

lemma probe_pure (u x : V) : probe (form u ^ 6) x =
    64 * 73131075 * (x ⬝ᵥ u)^6 - 3920560 * ((u ⬝ᵥ u)*(x ⬝ᵥ x))^3 -
    176566804 * ((u ⬝ᵥ u)*(x ⬝ᵥ x))^2 * (4 * (x ⬝ᵥ u)^2 - (u ⬝ᵥ u)*(x ⬝ᵥ x)) := by
  have hr : eval x rad = x ⬝ᵥ x := by simp [rad, dotProduct, sq]
  have hm : mass (form u^6) = 120 * (u ⬝ᵥ u)^3 := by
    simp only [mass, map_pow, form_eval]
    exact moment_pow u
  simp only [probe, corrected, map_sub, map_mul, map_pow, eval_C, form_eval, hm, pure_score, hr]
  ring

lemma dir_add (p q : P) (v : V) : dir (p+q) v = dir p v + dir q v := by
  simp only [dir, map_add, mul_add, sum_add_distrib]

lemma dir_C (c : ℝ) (p : P) (v : V) : dir (C c * p) v = C c * dir p v := by
  simp only [dir, pderiv_C_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma probe_lin (p q : P) (x : V) : probe (p+q) x = probe p x + probe q x := by
  simp only [probe, corrected, score, mass, moment, dir_add, map_add, map_mul, map_sub, eval_C,
    mul_add, sum_add_distrib]
  ring

lemma probe_C (c : ℝ) (p : P) (x : V) : probe (C c * p) x = c * probe p x := by
  have hm : mass (C c * p) = c * mass p := by
    simp only [mass, moment, map_mul, eval_C, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hs : score (C c * p) x x = c * score p x x := by
    simp only [score, moment, dir_C, map_mul, eval_C, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [probe, corrected, hm, hs, map_sub, map_mul, eval_C]
  ring

end ConvexSextic46
end
end PartFinite
