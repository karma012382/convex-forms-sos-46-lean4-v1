module

public import ConvexSextic46.Avg
public import ConvexSextic46.Gram

@[expose] public section

/-! All convex real quaternary sextics are sums of squares. The final declarations have no assumptions beyond homogeneity and convexity. -/

section PartAvg
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

lemma term0 (U X D : ℝ) (a b c : W3) :
    64 * (w3 0 * (momentBody U X D (s3 0 ⬝ᵥ a) (s3 0 ⬝ᵥ b) (s3 0 ⬝ᵥ c) +
      momentBody U X D (-s3 0 ⬝ᵥ a) (-s3 0 ⬝ᵥ b) (-s3 0 ⬝ᵥ c))) =
      40 * pair1 U X D (((a 0))) (((b 0))) (((c 0))) := by
  have same (v : W3) : s3 0 ⬝ᵥ v = (1)*((v 0)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]
  have wt : w3 0 = 40 := by norm_num [w3]
  have hs : (1 : ℝ)^2 = 1/1 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair1_val]
  ring

lemma term1 (U X D : ℝ) (a b c : W3) :
    64 * (w3 1 * (momentBody U X D (s3 1 ⬝ᵥ a) (s3 1 ⬝ᵥ b) (s3 1 ⬝ᵥ c) +
      momentBody U X D (-s3 1 ⬝ᵥ a) (-s3 1 ⬝ᵥ b) (-s3 1 ⬝ᵥ c))) =
      40 * pair1 U X D (((a 1))) (((b 1))) (((c 1))) := by
  have same (v : W3) : s3 1 ⬝ᵥ v = (1)*((v 1)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]
  have wt : w3 1 = 40 := by norm_num [w3]
  have hs : (1 : ℝ)^2 = 1/1 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair1_val]
  ring

lemma term2 (U X D : ℝ) (a b c : W3) :
    64 * (w3 2 * (momentBody U X D (s3 2 ⬝ᵥ a) (s3 2 ⬝ᵥ b) (s3 2 ⬝ᵥ c) +
      momentBody U X D (-s3 2 ⬝ᵥ a) (-s3 2 ⬝ᵥ b) (-s3 2 ⬝ᵥ c))) =
      40 * pair1 U X D (((a 2))) (((b 2))) (((c 2))) := by
  have same (v : W3) : s3 2 ⬝ᵥ v = (1)*((v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]
  have wt : w3 2 = 40 := by norm_num [w3]
  have hs : (1 : ℝ)^2 = 1/1 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair1_val]
  ring

lemma term3 (U X D : ℝ) (a b c : W3) :
    64 * (w3 3 * (momentBody U X D (s3 3 ⬝ᵥ a) (s3 3 ⬝ᵥ b) (s3 3 ⬝ᵥ c) +
      momentBody U X D (-s3 3 ⬝ᵥ a) (-s3 3 ⬝ᵥ b) (-s3 3 ⬝ᵥ c))) =
      4 * pair2 U X D (((a 0) + (a 1))) (((b 0) + (b 1))) (((c 0) + (c 1))) := by
  have same (v : W3) : s3 3 ⬝ᵥ v = (Real.sqrt 2/2)*((v 0) + (v 1)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 3 = 32 := by norm_num [w3]
  have hs : (Real.sqrt 2/2 : ℝ)^2 = 1/2 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair2_val]
  ring

lemma term4 (U X D : ℝ) (a b c : W3) :
    64 * (w3 4 * (momentBody U X D (s3 4 ⬝ᵥ a) (s3 4 ⬝ᵥ b) (s3 4 ⬝ᵥ c) +
      momentBody U X D (-s3 4 ⬝ᵥ a) (-s3 4 ⬝ᵥ b) (-s3 4 ⬝ᵥ c))) =
      4 * pair2 U X D (((a 0) + -(a 1))) (((b 0) + -(b 1))) (((c 0) + -(c 1))) := by
  have same (v : W3) : s3 4 ⬝ᵥ v = (Real.sqrt 2/2)*((v 0) + -(v 1)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 4 = 32 := by norm_num [w3]
  have hs : (Real.sqrt 2/2 : ℝ)^2 = 1/2 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair2_val]
  ring

lemma term5 (U X D : ℝ) (a b c : W3) :
    64 * (w3 5 * (momentBody U X D (s3 5 ⬝ᵥ a) (s3 5 ⬝ᵥ b) (s3 5 ⬝ᵥ c) +
      momentBody U X D (-s3 5 ⬝ᵥ a) (-s3 5 ⬝ᵥ b) (-s3 5 ⬝ᵥ c))) =
      4 * pair2 U X D (((a 0) + (a 2))) (((b 0) + (b 2))) (((c 0) + (c 2))) := by
  have same (v : W3) : s3 5 ⬝ᵥ v = (Real.sqrt 2/2)*((v 0) + (v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 5 = 32 := by norm_num [w3]
  have hs : (Real.sqrt 2/2 : ℝ)^2 = 1/2 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair2_val]
  ring

lemma term6 (U X D : ℝ) (a b c : W3) :
    64 * (w3 6 * (momentBody U X D (s3 6 ⬝ᵥ a) (s3 6 ⬝ᵥ b) (s3 6 ⬝ᵥ c) +
      momentBody U X D (-s3 6 ⬝ᵥ a) (-s3 6 ⬝ᵥ b) (-s3 6 ⬝ᵥ c))) =
      4 * pair2 U X D (((a 0) + -(a 2))) (((b 0) + -(b 2))) (((c 0) + -(c 2))) := by
  have same (v : W3) : s3 6 ⬝ᵥ v = (Real.sqrt 2/2)*((v 0) + -(v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 6 = 32 := by norm_num [w3]
  have hs : (Real.sqrt 2/2 : ℝ)^2 = 1/2 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair2_val]
  ring

lemma term7 (U X D : ℝ) (a b c : W3) :
    64 * (w3 7 * (momentBody U X D (s3 7 ⬝ᵥ a) (s3 7 ⬝ᵥ b) (s3 7 ⬝ᵥ c) +
      momentBody U X D (-s3 7 ⬝ᵥ a) (-s3 7 ⬝ᵥ b) (-s3 7 ⬝ᵥ c))) =
      4 * pair2 U X D (((a 1) + (a 2))) (((b 1) + (b 2))) (((c 1) + (c 2))) := by
  have same (v : W3) : s3 7 ⬝ᵥ v = (Real.sqrt 2/2)*((v 1) + (v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 7 = 32 := by norm_num [w3]
  have hs : (Real.sqrt 2/2 : ℝ)^2 = 1/2 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair2_val]
  ring

lemma term8 (U X D : ℝ) (a b c : W3) :
    64 * (w3 8 * (momentBody U X D (s3 8 ⬝ᵥ a) (s3 8 ⬝ᵥ b) (s3 8 ⬝ᵥ c) +
      momentBody U X D (-s3 8 ⬝ᵥ a) (-s3 8 ⬝ᵥ b) (-s3 8 ⬝ᵥ c))) =
      4 * pair2 U X D (((a 1) + -(a 2))) (((b 1) + -(b 2))) (((c 1) + -(c 2))) := by
  have same (v : W3) : s3 8 ⬝ᵥ v = (Real.sqrt 2/2)*((v 1) + -(v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 8 = 32 := by norm_num [w3]
  have hs : (Real.sqrt 2/2 : ℝ)^2 = 1/2 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair2_val]
  ring

lemma term9 (U X D : ℝ) (a b c : W3) :
    64 * (w3 9 * (momentBody U X D (s3 9 ⬝ᵥ a) (s3 9 ⬝ᵥ b) (s3 9 ⬝ᵥ c) +
      momentBody U X D (-s3 9 ⬝ᵥ a) (-s3 9 ⬝ᵥ b) (-s3 9 ⬝ᵥ c))) =
      1 * pair3 U X D (((a 0) + (a 1) + (a 2))) (((b 0) + (b 1) + (b 2))) (((c 0) + (c 1) + (c 2))) := by
  have same (v : W3) : s3 9 ⬝ᵥ v = (Real.sqrt 3/3)*((v 0) + (v 1) + (v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 9 = 27 := by norm_num [w3]
  have hs : (Real.sqrt 3/3 : ℝ)^2 = 1/3 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair3_val]
  ring

lemma term10 (U X D : ℝ) (a b c : W3) :
    64 * (w3 10 * (momentBody U X D (s3 10 ⬝ᵥ a) (s3 10 ⬝ᵥ b) (s3 10 ⬝ᵥ c) +
      momentBody U X D (-s3 10 ⬝ᵥ a) (-s3 10 ⬝ᵥ b) (-s3 10 ⬝ᵥ c))) =
      1 * pair3 U X D (((a 0) + (a 1) + -(a 2))) (((b 0) + (b 1) + -(b 2))) (((c 0) + (c 1) + -(c 2))) := by
  have same (v : W3) : s3 10 ⬝ᵥ v = (Real.sqrt 3/3)*((v 0) + (v 1) + -(v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 10 = 27 := by norm_num [w3]
  have hs : (Real.sqrt 3/3 : ℝ)^2 = 1/3 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair3_val]
  ring

lemma term11 (U X D : ℝ) (a b c : W3) :
    64 * (w3 11 * (momentBody U X D (s3 11 ⬝ᵥ a) (s3 11 ⬝ᵥ b) (s3 11 ⬝ᵥ c) +
      momentBody U X D (-s3 11 ⬝ᵥ a) (-s3 11 ⬝ᵥ b) (-s3 11 ⬝ᵥ c))) =
      1 * pair3 U X D (((a 0) + -(a 1) + (a 2))) (((b 0) + -(b 1) + (b 2))) (((c 0) + -(c 1) + (c 2))) := by
  have same (v : W3) : s3 11 ⬝ᵥ v = (Real.sqrt 3/3)*((v 0) + -(v 1) + (v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 11 = 27 := by norm_num [w3]
  have hs : (Real.sqrt 3/3 : ℝ)^2 = 1/3 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair3_val]
  ring

lemma term12 (U X D : ℝ) (a b c : W3) :
    64 * (w3 12 * (momentBody U X D (s3 12 ⬝ᵥ a) (s3 12 ⬝ᵥ b) (s3 12 ⬝ᵥ c) +
      momentBody U X D (-s3 12 ⬝ᵥ a) (-s3 12 ⬝ᵥ b) (-s3 12 ⬝ᵥ c))) =
      1 * pair3 U X D (((a 0) + -(a 1) + -(a 2))) (((b 0) + -(b 1) + -(b 2))) (((c 0) + -(c 1) + -(c 2))) := by
  have same (v : W3) : s3 12 ⬝ᵥ v = (Real.sqrt 3/3)*((v 0) + -(v 1) + -(v 2)) := by
    norm_num [s3,dotProduct,Fin.sum_univ_succ]; ring
  have wt : w3 12 = 27 := by norm_num [w3]
  have hs : (Real.sqrt 3/3 : ℝ)^2 = 1/3 := by norm_num [div_pow,Real.sq_sqrt]
  rw [mul_left_comm (64:ℝ),neg_dotProduct,neg_dotProduct,neg_dotProduct,same a,same b,same c,even_body,hs,wt,← pair3_val]
  ring

theorem avg_first (U X D : ℝ) (a b c : W3) :
    840 * (64 * ave (fun s => momentBody U X D (s ⬝ᵥ a) (s ⬝ᵥ b) (s ⬝ᵥ c))) =
      mw U X D (a ⬝ᵥ a) (a ⬝ᵥ b) (a ⬝ᵥ c) (b ⬝ᵥ b) (b ⬝ᵥ c) (c ⬝ᵥ c) := by
  have clear (a : ℝ) : 840*(64*(a/840)) = 64*a := by ring
  rw [ave, clear, mul_sum]
  have he (u v : W3) : u ⬝ᵥ v = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
    norm_num [dotProduct, Fin.sum_univ_succ]; ring
  simp only [he a a, he a b, he a c, he b b, he b c, he c c]
  rw [← orb]
  have hsum (f : Fin 13 → ℝ) : ∑ i,f i = (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + f 12)))))))))))) := by
    norm_num [Fin.sum_univ_succ]
  rw [hsum]
  simp only [term0,term1,term2,term3,term4,term5,term6,term7,term8,term9,term10,term11,term12]
  rfl

end Plane
end ConvexSextic46
end
end PartAvg

section PartFinalB
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

lemma ave_mul (c : ℝ) (f : W3 → ℝ) : ave (fun s => c * f s) = c * ave f := by
  unfold ave
  simp only [← mul_add]
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma ave_add (f g : W3 → ℝ) : ave (fun s => f s + g s) = ave f + ave g := by
  unfold ave
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma ave_c (c : ℝ) : ave (fun _ => c) = c := by
  simpa only [ave_one, mul_one] using ave_mul c (fun _ => 1)

lemma avg_second (u x : V) :
    ave (fun t => finalB (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) (t ⬝ᵥ psi u x)) =
      840 * (64 * momentGoal (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x)) := by
  simp only [finalB, ave_add, ave_mul, av6, av4, two_proj, ave_c, psi_id, momentGoal]
  ring

lemma gram_reduction (t : W3) (ht : t ⬝ᵥ t = 1) (u x : V) :
    mw (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x)
      (H t u u ⬝ᵥ H t u u) (H t u u ⬝ᵥ H t x x) (H t u u ⬝ᵥ H t u x)
      (H t x x ⬝ᵥ H t x x) (H t x x ⬝ᵥ H t u x) (H t u x ⬝ᵥ H t u x) =
    finalB (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) (t ⬝ᵥ psi u x) := by
  have he : H t x x ⬝ᵥ H t u x = (x ⬝ᵥ x) * (u ⬝ᵥ x) := by
    rw [H_sym t u x, H_pair t ht, J_zero, zero_mul, sub_zero, dotProduct_comm x u]
  rw [he,H_mixed t ht u x,H_pair t ht,H_pair t ht,H_pair t ht,H_pair t ht]
  simp only [J_zero,zero_mul,zero_pow (by decide : 2 ≠ 0), neg_zero,add_zero, J_dot t u x, ← sq,sub_eq_add_neg]
  simpa only [← sq,sub_eq_add_neg] using reduceG (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) (t ⬝ᵥ psi u x)

theorem average_identity : AverageIdentity := by
  intro u x
  have ha : ∀ t : W3, t ⬝ᵥ t = 1 →
      840 * (64 * ave (fun s => momentBody (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x)
       (s ⬝ᵥ H t u u) (s ⬝ᵥ H t x x) (s ⬝ᵥ H t u x))) =
        finalB (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x) (t ⬝ᵥ psi u x) := by
    intro t ht
    rw [avg_first, gram_reduction t ht]
  have hh := (ave_congr ha).trans (avg_second u x)
  rw [ave_mul, ave_mul] at hh
  exact mul_left_cancel₀ (by norm_num : (64:ℝ) ≠ 0)
    (mul_left_cancel₀ (by norm_num : (840:ℝ) ≠ 0) hh)

theorem corrected_sos {p : P} (hp : p.IsHomogeneous 6) (hc : Cv p)
    (hb : Balanced p) : IsSOS46 (corrected p) :=
  balanced_plane baseOp gp_good op_matches average_identity p hp hb (hess_psd hc)

end Plane
open Plane

/-- Every convex real quaternary sextic is a finite sum of squares of cubic forms. -/
theorem convex_sextic4_sos (f : MvPolynomial (Fin 4) ℝ) (hf : f.IsHomogeneous 6)
    (hc : ConvexOn ℝ Set.univ fun x : Fin 4 → ℝ => eval x f) : IsSOS46 f :=
  via_plane baseOp gp_good op_matches average_identity f hf hc

theorem convex_sextic4_sos_explicit (f : MvPolynomial (Fin 4) ℝ) (hf : f.IsHomogeneous 6)
    (hc : ConvexOn ℝ Set.univ fun x : Fin 4 → ℝ => eval x f) :
    ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin 4) ℝ),
      (∀ i, (s i).IsHomogeneous 3) ∧ f = ∑ i, s i ^ 2 :=
  convex_sextic4_sos f hf hc
end ConvexSextic46
end
end PartFinalB
