module

public import ConvexSextic46.Finite
public import Mathlib.Data.Nat.Factors

@[expose] public section

/-! Real cubic transfer. Positive functionals on two-planes, unit quaternion frames and binary interpolation. -/

section PartFunc
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

def Good (f : V → ℝ) : Prop := ∃ p : P, IsSOS46 p ∧ ∀ x, f x = eval x p
def Deg (d : ℕ) (f : V → ℝ) : Prop := ∃ p : P, p.IsHomogeneous d ∧ ∀ x, f x = eval x p

lemma Deg.add {d : ℕ} {f g} (hf : Deg d f) (hg : Deg d g) : Deg d fun x => f x + g x := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p+q,hp.add hq,fun x => by simp only [ep,eq,map_add]⟩

lemma Deg.mul {d e : ℕ} {f g} (hf : Deg d f) (hg : Deg e g) : Deg (d+e) fun x => f x * g x := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p*q,hp.mul hq,fun x => by simp only [ep,eq,map_mul]⟩

lemma Deg.pow {d : ℕ} {f} (hf : Deg d f) (k : ℕ) : Deg (d*k) fun x => f x ^ k := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨p^k,hp.pow k,fun x => by simp only [ep,map_pow]⟩

lemma Deg.left {d : ℕ} (a : ℝ) {f} (hf : Deg d f) : Deg d fun x => a * f x := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨C a*p,hp.C_mul a,fun x => by simp only [ep,map_mul,eval_C]⟩

lemma Deg.var (i : I) : Deg 1 fun x => x i :=
  ⟨X i,isHomogeneous_X ℝ i,fun _ => by rw [eval_X]⟩

lemma Good.sq {f} (hf : Deg 3 f) : Good fun x => f x ^ 2 := by
  obtain ⟨p,hp,ep⟩ := hf
  refine ⟨p^2, ⟨1,fun _ => p,fun _ => hp,by simp⟩,fun x => by simp only [ep,map_pow]⟩

lemma Good.add {f g} (hf : Good f) (hg : Good g) : Good fun x => f x + g x := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨p+q,hp.add hq,fun x => by simp only [ep,eq,map_add]⟩

lemma Good.mul {a : ℝ} (ha : 0 ≤ a) {f} (hf : Good f) : Good fun x => a * f x := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨C a*p,hp.scale_nonneg ha,fun x => by simp only [ep,map_mul,eval_C]⟩

lemma Good.comp {f} (hf : Good f) (L : V →ₗ[ℝ] V) : Good fun x => f (L x) := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨pull L p,hp.pullback L,fun x => by simp only [ep,pull_eval]⟩

lemma Good.sum {κ : Type} [Fintype κ] (f : κ → V → ℝ) (hf : ∀ k, Good (f k)) :
    Good fun x => ∑ k, f k x := by
  unfold Good at hf
  choose p hp ep using hf
  exact ⟨∑ i,p i, IsSOS46.sum _ _ hp,fun x => by simp only [map_sum,ep]⟩

lemma Good.finish {p : P} (hf : Good fun x => eval x p) : IsSOS46 p := by
  obtain ⟨q,hq,he⟩ := hf
  rwa [MvPolynomial.funext (p := p) (q := q) he]

def yz (x : V) : ℝ := (x 2)^2+(x 3)^2
def yy (x : V) : V := ![0,0,x 2,x 3]

lemma yz_deg : Deg 2 yz := ((Deg.var 2).pow 2).add ((Deg.var 3).pow 2)
lemma yy_deg (u : V) : Deg 1 fun x => u ⬝ᵥ yy x := by
  simpa [yy,dotProduct,Fin.sum_univ_succ] using
    (Deg.add (Deg.left (u 2) (Deg.var 2)) (Deg.left (u 3) (Deg.var 3)))

end Plane
end ConvexSextic46
end
end PartFunc

section PartAlg
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

namespace Cert
abbrev Tbl := List (ℕ × ℤ)

def mon (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k.primeFactorsList.map v).prod

lemma mon_one (v : ℕ → ℝ) : mon v 1 = 1 := by simp [mon]
lemma mon_prime (v : ℕ → ℝ) (k : ℕ) (h : Nat.Prime k) : mon v k = v k := by
  simp [mon,h.ne_zero,Nat.primeFactorsList_prime h]
lemma mon_mul (v : ℕ → ℝ) (i j : ℕ) : mon v (i*j) = mon v i * mon v j := by
  by_cases hi : i = 0
  · simp [mon,hi]
  by_cases hj : j = 0
  · simp [mon,hj]
  simpa [mon,hi,hj,mul_ne_zero hi hj] using ((Nat.perm_primeFactorsList_mul hi hj).map v).prod_eq

def val (v : ℕ → ℝ) : Tbl → ℝ
  | [] => 0
  | (k,n)::s => n * mon v k + val v s

def place (k : ℕ) (n : ℤ) (s : Tbl) : Tbl :=
  if n == 0 then s else (k,n)::s

def pushMerge (i : ℕ) (n : ℤ) (s : Tbl) (f : Tbl → Tbl) : Tbl → Tbl
  | [] => (i,n)::s
  | (j,m)::t => if i == j then place i (n+m) (f t)
        else if i < j then (i,n)::f ((j,m)::t)
        else (j,m)::pushMerge i n s f t

def merge : Tbl → Tbl → Tbl
  | [] => id
  | (i,n)::s => pushMerge i n s (merge s)

lemma place_val (v : ℕ → ℝ) (k : ℕ) (n : ℤ) (s : Tbl) :
    val v (place k n s) = n * mon v k + val v s := by
  unfold place
  by_cases h : n = 0 <;> simp [h,val]

lemma merge_val (v : ℕ → ℝ) (s t : Tbl) : val v (merge s t) = val v s + val v t := by
  induction s generalizing t with
  | nil => simp [merge,val]
  | cons a s ih =>
    obtain ⟨i,n⟩ := a
    induction t with
    | nil => simp [merge,pushMerge,val]
    | cons b t it =>
      obtain ⟨j,m⟩ := b
      rw [merge] at it ⊢
      simp only [pushMerge,beq_iff_eq]
      split_ifs with h h'
      · subst j; rw [place_val, ih]; simp [val]; ring
      · rw [val, ih]; simp only [val]; ring
      · rw [val, it]; simp only [val]; ring

def shift (i : ℕ) (n : ℤ) : Tbl → Tbl
  | [] => []
  | (j,m)::s => (i*j,n*m)::shift i n s
def times (t : Tbl) : Tbl → Tbl
  | [] => []
  | (i,n)::s => merge (shift i n t) (times t s)
def pwr (s : Tbl) : ℕ → Tbl
  | 0 => [(1,1)]
  | n+1 => times s (pwr s n)

lemma shift_val (v : ℕ → ℝ) (i : ℕ) (n : ℤ) (s : Tbl) :
    val v (shift i n s) = (n * mon v i) * val v s := by
  induction s with
  | nil => simp [shift,val]
  | cons a s ih => obtain ⟨j,m⟩ := a; rw [shift, val, mon_mul, ih, val, Int.cast_mul]; ring

lemma times_val (v : ℕ → ℝ) (s t : Tbl) : val v (times t s) = val v s * val v t := by
  induction s with
  | nil => simp [times,val]
  | cons a s ih => obtain ⟨j,m⟩ := a; rw [times,merge_val,shift_val,ih,val]; ring

lemma pwr_val (v : ℕ → ℝ) (s : Tbl) (n : ℕ) : val v (pwr s n) = (val v s)^n := by
  induction n with
  | zero => simp [pwr,val,mon_one]
  | succ n ih => rw [pwr,times_val,ih,pow_succ]

inductive E where
  | var : ℕ → E
  | num : ℕ → E
  | neg : E → E
  | add : E → E → E
  | mul : E → E → E
  | pow : E → ℕ → E

def norm : E → Tbl
  | .num n => place 1 n []
  | .var i => [(i,1)]
  | .neg a => shift 1 (-1) (norm a)
  | .add a b => merge (norm a) (norm b)
  | .mul a b => times (norm b) (norm a)
  | .pow a n => pwr (norm a) n

def ev (v : ℕ → ℝ) : E → ℝ
  | .num n => if n == 0 then 0 else if n == 1 then 1 else n
  | .var i => mon v i
  | .neg a => -ev v a
  | .add a b => ev v a + ev v b
  | .mul a b => ev v a * ev v b
  | .pow a n => ev v a ^ n

theorem valid (v : ℕ → ℝ) (a : E) : ev v a = val v (norm a) := by
  induction a <;> simp [ev,norm,place_val,merge_val,shift_val,times_val,pwr_val,val,mon_one, *]
  split_ifs with h h' <;> simp_all

theorem sound (v : ℕ → ℝ) (a b : E) (h : norm a = norm b) : ev v a = ev v b := by
  rw [valid, valid, h]
end Cert

end Plane
end ConvexSextic46
end
end PartAlg

section PartKern
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane
def ker (U Q R T D : ℝ) : ℝ :=
  (2917616768*R^4*D^2 + 3022035968*R^5*D + 730353408*R^6 + (-379581376)*U*R^2*T*D^2 + (-786422016)*U*R^3*T*D + (-357492736)*U*R^4*T + 1726191232*U*Q*R^2*D^2 + (-263336448)*U*Q*R^3*D + (-465273120)*U*Q*R^4 + 22242264*U^2*T^2*D^2 + 34630448*U^2*R*T^2*D + 32503240*U^2*R^2*T^2 + (-47255296)*U^2*Q*T*D^2 + (-79914928)*U^2*Q*R*T*D + 166203176*U^2*Q*R^2*T + 62268928*U^2*Q^2*D^2 + (-302116128)*U^2*Q^2*R*D + 77609184*U^2*Q^2*R^2 + 9503928*U^3*Q*T^2 + (-3913260)*U^3*Q^2*T + 7337276*U^3*Q^3)

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
def gp (a b c d e f g h i z w y : ℝ) : ℝ :=
  ((a*a)*(9503928*w^2*y^2 + (-3913260)*w^4*y + 7337276*w^6 + 42007168*z^2*y^2 + 158376656*z^2*w^2*y + 99621012*z^2*w^4 + (-195202820)*z^4*y + (-288042924)*z^4*w^2 + 350026748*z^6) + (a*b)*((-37182544)*z*w*y^2 + 32593200*z*w^3*y + (-128977728)*z*w^5 + (-652874320)*z^3*w*y + (-604287616)*z^3*w^3 + 985396928*z^5*w) + (a*c)*(34630448*z*y^2 + (-79914928)*z*w^2*y + (-302116128)*z*w^4 + (-866336944)*z^3*y + (-867568704)*z^3*w^2 + 2456583392*z^5) + (b*b)*(18382288*w^2*y^2 + (-10372388)*w^4*y + 7680508*w^6 + 87774664*z^2*y^2 + (-188852336)*z^2*w^2*y + 374516628*z^2*w^4 + 149494836*z^4*y + 1337404180*z^4*w^2 + 240214652*z^6) + (b*c)*(32648560*w*y^2 + (-34176496)*w^3*y + 35912032*w^5 + (-431927024)*z^2*w*y + 1644845248*z^2*w^3 + 4630969184*z^4*w) + (c*c)*(22242264*y^2 + (-47255296)*w^2*y + 62268928*w^4 + (-426836672)*z^2*y + 1850729088*z^2*w^2 + 4706076928*z^4) + (a*d + d*a)*(25547256*z*w*y^2 + 74953288*z*w^3*y + 71049024*z*w^5 + (-111172568)*z^3*w*y + (-236592032)*z^3*w^3 + 422712352*z^5*w) + (a*e + d*b)*((-13734816)*w^2*y^2 + 11377864*w^4*y + (-32416048)*w^6 + (-13588112)*z^2*y^2 + (-340486144)*z^2*w^2*y + (-429441360)*z^2*w^4 + (-9130248)*z^4*y + 872238320*z^4*w^2 + (-191443184)*z^6) + (a*f + d*c)*(495472*w*y^2 + (-11434608)*w^3*y + (-84507040)*w^5 + (-501813488)*z^2*w*y + (-759771712)*z^2*w^3 + 2346771296*z^4*w) + (b*e + e*b)*(25400552*z*w*y^2 + (-75905480)*z*w^3*y + 143493120*z*w^5 + 80702424*z^3*w*y + 811815648*z^3*w^3 + (-62030880)*z^5*w) + (b*f + e*c)*(495472*z*y^2 + (-210309872)*z*w^2*y + 702003552*z*w^4 + (-108602480)*z^3*y + 3180443072*z^3*w^2 + (-543596448)*z^5) + (c*f + f*c)*((-189790688)*z*w*y + 863095616*z*w^3 + 3780712384*z^3*w) + (a*g + d*d + g*a)*(16262000*w^2*y^2 + 19887388*w^4*y + 36934116*w^6 + 10016008*z^2*y^2 + (-19838256)*z^2*w^2*y + (-178652948)*z^2*w^4 + (-24966668)*z^4*y + 554352204*z^4*w^2 + 39585860*z^6) + (a*h + d*e + g*b)*((-12198576)*z*w*y^2 + (-130724336)*z*w^3*y + (-312750784)*z*w^5 + (-130724336)*z^3*w*y + 835205248*z^3*w^3 + (-312750784)*z^5*w) + (a*i + d*f + g*c)*(11213168*z*y^2 + (-279642736)*z*w^2*y + (-700375968)*z*w^4 + (-85306992)*z^3*y + 2539462848*z^3*w^2 + 217802848*z^5) + (b*h + e*e + h*b)*(10016008*w^2*y^2 + (-24966668)*w^4*y + 39585860*w^6 + 16262000*z^2*y^2 + (-19838256)*z^2*w^2*y + 554352204*z^2*w^4 + 19887388*z^4*y + (-178652948)*z^4*w^2 + 36934116*z^6) + (b*i + e*f + h*c)*(11213168*w*y^2 + (-85306992)*w^3*y + 217802848*w^5 + (-279642736)*z^2*w*y + 2539462848*z^2*w^3 + (-700375968)*z^4*w) + (c*i + f*f + i*c)*(7414088*y^2 + (-79015328)*w^2*y + 308454848*w^4 + (-79015328)*z^2*y + 3534526464*z^2*w^2 + 308454848*z^4) + (d*g + g*d)*(25400552*z*w*y^2 + 80702424*z*w^3*y + (-62030880)*z*w^5 + (-75905480)*z^3*w*y + 811815648*z^3*w^3 + 143493120*z^5*w) + (d*h + g*e)*((-13588112)*w^2*y^2 + (-9130248)*w^4*y + (-191443184)*w^6 + (-13734816)*z^2*y^2 + (-340486144)*z^2*w^2*y + 872238320*z^2*w^4 + 11377864*z^4*y + (-429441360)*z^4*w^2 + (-32416048)*z^6) + (d*i + g*f)*(495472*w*y^2 + (-108602480)*w^3*y + (-543596448)*w^5 + (-210309872)*z^2*w*y + 3180443072*z^2*w^3 + 702003552*z^4*w) + (e*h + h*e)*(25547256*z*w*y^2 + (-111172568)*z*w^3*y + 422712352*z*w^5 + 74953288*z^3*w*y + (-236592032)*z^3*w^3 + 71049024*z^5*w) + (e*i + h*f)*(495472*z*y^2 + (-501813488)*z*w^2*y + 2346771296*z*w^4 + (-11434608)*z^3*y + (-759771712)*z^3*w^2 + (-84507040)*z^5) + (f*i + i*f)*((-189790688)*z*w*y + 3780712384*z*w^3 + 863095616*z^3*w) + (g*g)*(87774664*w^2*y^2 + 149494836*w^4*y + 240214652*w^6 + 18382288*z^2*y^2 + (-188852336)*z^2*w^2*y + 1337404180*z^2*w^4 + (-10372388)*z^4*y + 374516628*z^4*w^2 + 7680508*z^6) + (g*h)*((-37182544)*z*w*y^2 + (-652874320)*z*w^3*y + 985396928*z*w^5 + 32593200*z^3*w*y + (-604287616)*z^3*w^3 + (-128977728)*z^5*w) + (g*i)*(32648560*z*y^2 + (-431927024)*z*w^2*y + 4630969184*z*w^4 + (-34176496)*z^3*y + 1644845248*z^3*w^2 + 35912032*z^5) + (h*h)*(42007168*w^2*y^2 + (-195202820)*w^4*y + 350026748*w^6 + 9503928*z^2*y^2 + 158376656*z^2*w^2*y + (-288042924)*z^2*w^4 + (-3913260)*z^4*y + 99621012*z^4*w^2 + 7337276*z^6) + (h*i)*(34630448*w*y^2 + (-866336944)*w^3*y + 2456583392*w^5 + (-79914928)*z^2*w*y + (-867568704)*z^2*w^3 + (-302116128)*z^4*w) + (i*i)*(22242264*y^2 + (-426836672)*w^2*y + 4706076928*w^4 + (-47255296)*z^2*y + 1850729088*z^2*w^2 + 62268928*z^4))
def rank_evalA : Cert.E := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.pow (.var 2) 3) (.pow (.var 2) 3)) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.num 9503928) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 3913260)) (.pow (.var 11) 4)) (.var 13))) (.mul (.num 7337276) (.pow (.var 11) 6))) (.mul (.mul (.num 42007168) (.pow (.var 7) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.num 158376656) (.pow (.var 7) 2)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.num 99621012) (.pow (.var 7) 2)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 195202820)) (.pow (.var 7) 4)) (.var 13))) (.mul (.mul (.neg (.num 288042924)) (.pow (.var 7) 4)) (.pow (.var 11) 2))) (.mul (.num 350026748) (.pow (.var 7) 6)))) (.mul (.mul (.pow (.var 2) 3) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.add (.add (.add (.add (.mul (.mul (.mul (.neg (.num 37182544)) (.var 7)) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.num 32593200) (.var 7)) (.pow (.var 11) 3)) (.var 13))) (.mul (.mul (.neg (.num 128977728)) (.var 7)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 652874320)) (.pow (.var 7) 3)) (.var 11)) (.var 13))) (.mul (.mul (.neg (.num 604287616)) (.pow (.var 7) 3)) (.pow (.var 11) 3))) (.mul (.mul (.num 985396928) (.pow (.var 7) 5)) (.var 11))))) (.mul (.mul (.pow (.var 2) 3) (.mul (.pow (.var 2) 2) (.var 5))) (.add (.add (.add (.add (.add (.mul (.mul (.num 34630448) (.var 7)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 79914928)) (.var 7)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.neg (.num 302116128)) (.var 7)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 866336944)) (.pow (.var 7) 3)) (.var 13))) (.mul (.mul (.neg (.num 867568704)) (.pow (.var 7) 3)) (.pow (.var 11) 2))) (.mul (.num 2456583392) (.pow (.var 7) 5))))) (.mul (.mul (.mul (.pow (.var 2) 2) (.var 3)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.num 18382288) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 10372388)) (.pow (.var 11) 4)) (.var 13))) (.mul (.num 7680508) (.pow (.var 11) 6))) (.mul (.mul (.num 87774664) (.pow (.var 7) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.neg (.num 188852336)) (.pow (.var 7) 2)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.num 374516628) (.pow (.var 7) 2)) (.pow (.var 11) 4))) (.mul (.mul (.num 149494836) (.pow (.var 7) 4)) (.var 13))) (.mul (.mul (.num 1337404180) (.pow (.var 7) 4)) (.pow (.var 11) 2))) (.mul (.num 240214652) (.pow (.var 7) 6))))) (.mul (.mul (.mul (.pow (.var 2) 2) (.var 3)) (.mul (.pow (.var 2) 2) (.var 5))) (.add (.add (.add (.add (.add (.mul (.mul (.num 32648560) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 34176496)) (.pow (.var 11) 3)) (.var 13))) (.mul (.num 35912032) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 431927024)) (.pow (.var 7) 2)) (.var 11)) (.var 13))) (.mul (.mul (.num 1644845248) (.pow (.var 7) 2)) (.pow (.var 11) 3))) (.mul (.mul (.num 4630969184) (.pow (.var 7) 4)) (.var 11))))) (.mul (.mul (.mul (.pow (.var 2) 2) (.var 5)) (.mul (.pow (.var 2) 2) (.var 5))) (.add (.add (.add (.add (.add (.mul (.num 22242264) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 47255296)) (.pow (.var 11) 2)) (.var 13))) (.mul (.num 62268928) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 426836672)) (.pow (.var 7) 2)) (.var 13))) (.mul (.mul (.num 1850729088) (.pow (.var 7) 2)) (.pow (.var 11) 2))) (.mul (.num 4706076928) (.pow (.var 7) 4))))) (.mul (.add (.mul (.pow (.var 2) 3) (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3))) (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.pow (.var 2) 3))) (.add (.add (.add (.add (.add (.mul (.mul (.mul (.num 25547256) (.var 7)) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.num 74953288) (.var 7)) (.pow (.var 11) 3)) (.var 13))) (.mul (.mul (.num 71049024) (.var 7)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 111172568)) (.pow (.var 7) 3)) (.var 11)) (.var 13))) (.mul (.mul (.neg (.num 236592032)) (.pow (.var 7) 3)) (.pow (.var 11) 3))) (.mul (.mul (.num 422712352) (.pow (.var 7) 5)) (.var 11))))) (.mul (.add (.mul (.pow (.var 2) 3) (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2))) (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.neg (.num 13734816)) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.mul (.mul (.num 11377864) (.pow (.var 11) 4)) (.var 13))) (.mul (.neg (.num 32416048)) (.pow (.var 11) 6))) (.mul (.mul (.neg (.num 13588112)) (.pow (.var 7) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.neg (.num 340486144)) (.pow (.var 7) 2)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.neg (.num 429441360)) (.pow (.var 7) 2)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 9130248)) (.pow (.var 7) 4)) (.var 13))) (.mul (.mul (.num 872238320) (.pow (.var 7) 4)) (.pow (.var 11) 2))) (.mul (.neg (.num 191443184)) (.pow (.var 7) 6))))) (.mul (.add (.mul (.pow (.var 2) 3) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5))) (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.mul (.pow (.var 2) 2) (.var 5)))) (.add (.add (.add (.add (.add (.mul (.mul (.num 495472) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 11434608)) (.pow (.var 11) 3)) (.var 13))) (.mul (.neg (.num 84507040)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 501813488)) (.pow (.var 7) 2)) (.var 11)) (.var 13))) (.mul (.mul (.neg (.num 759771712)) (.pow (.var 7) 2)) (.pow (.var 11) 3))) (.mul (.mul (.num 2346771296) (.pow (.var 7) 4)) (.var 11))))) (.mul (.add (.mul (.mul (.pow (.var 2) 2) (.var 3)) (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2))) (.mul (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.add (.add (.add (.add (.mul (.mul (.mul (.num 25400552) (.var 7)) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 75905480)) (.var 7)) (.pow (.var 11) 3)) (.var 13))) (.mul (.mul (.num 143493120) (.var 7)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.num 80702424) (.pow (.var 7) 3)) (.var 11)) (.var 13))) (.mul (.mul (.num 811815648) (.pow (.var 7) 3)) (.pow (.var 11) 3))) (.mul (.mul (.neg (.num 62030880)) (.pow (.var 7) 5)) (.var 11))))) (.mul (.add (.mul (.mul (.pow (.var 2) 2) (.var 3)) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5))) (.mul (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)) (.mul (.pow (.var 2) 2) (.var 5)))) (.add (.add (.add (.add (.add (.mul (.mul (.num 495472) (.var 7)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 210309872)) (.var 7)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.num 702003552) (.var 7)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 108602480)) (.pow (.var 7) 3)) (.var 13))) (.mul (.mul (.num 3180443072) (.pow (.var 7) 3)) (.pow (.var 11) 2))) (.mul (.neg (.num 543596448)) (.pow (.var 7) 5))))) (.mul (.add (.mul (.mul (.pow (.var 2) 2) (.var 5)) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5))) (.mul (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)) (.mul (.pow (.var 2) 2) (.var 5)))) (.add (.add (.mul (.mul (.mul (.neg (.num 189790688)) (.var 7)) (.var 11)) (.var 13)) (.mul (.mul (.num 863095616) (.var 7)) (.pow (.var 11) 3))) (.mul (.mul (.num 3780712384) (.pow (.var 7) 3)) (.var 11))))) (.mul (.add (.add (.mul (.pow (.var 2) 3) (.mul (.var 2) (.pow (.var 3) 2))) (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)))) (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.pow (.var 2) 3))) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.num 16262000) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.mul (.mul (.num 19887388) (.pow (.var 11) 4)) (.var 13))) (.mul (.num 36934116) (.pow (.var 11) 6))) (.mul (.mul (.num 10016008) (.pow (.var 7) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.neg (.num 19838256)) (.pow (.var 7) 2)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.neg (.num 178652948)) (.pow (.var 7) 2)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 24966668)) (.pow (.var 7) 4)) (.var 13))) (.mul (.mul (.num 554352204) (.pow (.var 7) 4)) (.pow (.var 11) 2))) (.mul (.num 39585860) (.pow (.var 7) 6))))) (.mul (.add (.add (.mul (.pow (.var 2) 3) (.pow (.var 3) 3)) (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)))) (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.add (.add (.add (.add (.mul (.mul (.mul (.neg (.num 12198576)) (.var 7)) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 130724336)) (.var 7)) (.pow (.var 11) 3)) (.var 13))) (.mul (.mul (.neg (.num 312750784)) (.var 7)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 130724336)) (.pow (.var 7) 3)) (.var 11)) (.var 13))) (.mul (.mul (.num 835205248) (.pow (.var 7) 3)) (.pow (.var 11) 3))) (.mul (.mul (.neg (.num 312750784)) (.pow (.var 7) 5)) (.var 11))))) (.mul (.add (.add (.mul (.pow (.var 2) 3) (.mul (.pow (.var 3) 2) (.var 5))) (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)))) (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.mul (.pow (.var 2) 2) (.var 5)))) (.add (.add (.add (.add (.add (.mul (.mul (.num 11213168) (.var 7)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 279642736)) (.var 7)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.neg (.num 700375968)) (.var 7)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 85306992)) (.pow (.var 7) 3)) (.var 13))) (.mul (.mul (.num 2539462848) (.pow (.var 7) 3)) (.pow (.var 11) 2))) (.mul (.num 217802848) (.pow (.var 7) 5))))) (.mul (.add (.add (.mul (.mul (.pow (.var 2) 2) (.var 3)) (.pow (.var 3) 3)) (.mul (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)) (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)))) (.mul (.pow (.var 3) 3) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.num 10016008) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 24966668)) (.pow (.var 11) 4)) (.var 13))) (.mul (.num 39585860) (.pow (.var 11) 6))) (.mul (.mul (.num 16262000) (.pow (.var 7) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.neg (.num 19838256)) (.pow (.var 7) 2)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.num 554352204) (.pow (.var 7) 2)) (.pow (.var 11) 4))) (.mul (.mul (.num 19887388) (.pow (.var 7) 4)) (.var 13))) (.mul (.mul (.neg (.num 178652948)) (.pow (.var 7) 4)) (.pow (.var 11) 2))) (.mul (.num 36934116) (.pow (.var 7) 6))))) (.mul (.add (.add (.mul (.mul (.pow (.var 2) 2) (.var 3)) (.mul (.pow (.var 3) 2) (.var 5))) (.mul (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)))) (.mul (.pow (.var 3) 3) (.mul (.pow (.var 2) 2) (.var 5)))) (.add (.add (.add (.add (.add (.mul (.mul (.num 11213168) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 85306992)) (.pow (.var 11) 3)) (.var 13))) (.mul (.num 217802848) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 279642736)) (.pow (.var 7) 2)) (.var 11)) (.var 13))) (.mul (.mul (.num 2539462848) (.pow (.var 7) 2)) (.pow (.var 11) 3))) (.mul (.mul (.neg (.num 700375968)) (.pow (.var 7) 4)) (.var 11))))) (.mul (.add (.add (.mul (.mul (.pow (.var 2) 2) (.var 5)) (.mul (.pow (.var 3) 2) (.var 5))) (.mul (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)))) (.mul (.mul (.pow (.var 3) 2) (.var 5)) (.mul (.pow (.var 2) 2) (.var 5)))) (.add (.add (.add (.add (.add (.mul (.num 7414088) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 79015328)) (.pow (.var 11) 2)) (.var 13))) (.mul (.num 308454848) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 79015328)) (.pow (.var 7) 2)) (.var 13))) (.mul (.mul (.num 3534526464) (.pow (.var 7) 2)) (.pow (.var 11) 2))) (.mul (.num 308454848) (.pow (.var 7) 4))))) (.mul (.add (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.mul (.var 2) (.pow (.var 3) 2))) (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)))) (.add (.add (.add (.add (.add (.mul (.mul (.mul (.num 25400552) (.var 7)) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.num 80702424) (.var 7)) (.pow (.var 11) 3)) (.var 13))) (.mul (.mul (.neg (.num 62030880)) (.var 7)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 75905480)) (.pow (.var 7) 3)) (.var 11)) (.var 13))) (.mul (.mul (.num 811815648) (.pow (.var 7) 3)) (.pow (.var 11) 3))) (.mul (.mul (.num 143493120) (.pow (.var 7) 5)) (.var 11))))) (.mul (.add (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.pow (.var 3) 3)) (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)))) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.neg (.num 13588112)) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 9130248)) (.pow (.var 11) 4)) (.var 13))) (.mul (.neg (.num 191443184)) (.pow (.var 11) 6))) (.mul (.mul (.neg (.num 13734816)) (.pow (.var 7) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.neg (.num 340486144)) (.pow (.var 7) 2)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.num 872238320) (.pow (.var 7) 2)) (.pow (.var 11) 4))) (.mul (.mul (.num 11377864) (.pow (.var 7) 4)) (.var 13))) (.mul (.mul (.neg (.num 429441360)) (.pow (.var 7) 4)) (.pow (.var 11) 2))) (.mul (.neg (.num 32416048)) (.pow (.var 7) 6))))) (.mul (.add (.mul (.mul (.mul (.num 2) (.pow (.var 2) 2)) (.var 3)) (.mul (.pow (.var 3) 2) (.var 5))) (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)))) (.add (.add (.add (.add (.add (.mul (.mul (.num 495472) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 108602480)) (.pow (.var 11) 3)) (.var 13))) (.mul (.neg (.num 543596448)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 210309872)) (.pow (.var 7) 2)) (.var 11)) (.var 13))) (.mul (.mul (.num 3180443072) (.pow (.var 7) 2)) (.pow (.var 11) 3))) (.mul (.mul (.num 702003552) (.pow (.var 7) 4)) (.var 11))))) (.mul (.add (.mul (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)) (.pow (.var 3) 3)) (.mul (.pow (.var 3) 3) (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)))) (.add (.add (.add (.add (.add (.mul (.mul (.mul (.num 25547256) (.var 7)) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 111172568)) (.var 7)) (.pow (.var 11) 3)) (.var 13))) (.mul (.mul (.num 422712352) (.var 7)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.num 74953288) (.pow (.var 7) 3)) (.var 11)) (.var 13))) (.mul (.mul (.neg (.num 236592032)) (.pow (.var 7) 3)) (.pow (.var 11) 3))) (.mul (.mul (.num 71049024) (.pow (.var 7) 5)) (.var 11))))) (.mul (.add (.mul (.mul (.mul (.num 2) (.var 2)) (.pow (.var 3) 2)) (.mul (.pow (.var 3) 2) (.var 5))) (.mul (.pow (.var 3) 3) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)))) (.add (.add (.add (.add (.add (.mul (.mul (.num 495472) (.var 7)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 501813488)) (.var 7)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.num 2346771296) (.var 7)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 11434608)) (.pow (.var 7) 3)) (.var 13))) (.mul (.mul (.neg (.num 759771712)) (.pow (.var 7) 3)) (.pow (.var 11) 2))) (.mul (.neg (.num 84507040)) (.pow (.var 7) 5))))) (.mul (.add (.mul (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)) (.mul (.pow (.var 3) 2) (.var 5))) (.mul (.mul (.pow (.var 3) 2) (.var 5)) (.mul (.mul (.mul (.num 2) (.var 2)) (.var 3)) (.var 5)))) (.add (.add (.mul (.mul (.mul (.neg (.num 189790688)) (.var 7)) (.var 11)) (.var 13)) (.mul (.mul (.num 3780712384) (.var 7)) (.pow (.var 11) 3))) (.mul (.mul (.num 863095616) (.pow (.var 7) 3)) (.var 11))))) (.mul (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.mul (.var 2) (.pow (.var 3) 2))) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.num 87774664) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.mul (.mul (.num 149494836) (.pow (.var 11) 4)) (.var 13))) (.mul (.num 240214652) (.pow (.var 11) 6))) (.mul (.mul (.num 18382288) (.pow (.var 7) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.neg (.num 188852336)) (.pow (.var 7) 2)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.num 1337404180) (.pow (.var 7) 2)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 10372388)) (.pow (.var 7) 4)) (.var 13))) (.mul (.mul (.num 374516628) (.pow (.var 7) 4)) (.pow (.var 11) 2))) (.mul (.num 7680508) (.pow (.var 7) 6))))) (.mul (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.pow (.var 3) 3)) (.add (.add (.add (.add (.add (.mul (.mul (.mul (.neg (.num 37182544)) (.var 7)) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 652874320)) (.var 7)) (.pow (.var 11) 3)) (.var 13))) (.mul (.mul (.num 985396928) (.var 7)) (.pow (.var 11) 5))) (.mul (.mul (.mul (.num 32593200) (.pow (.var 7) 3)) (.var 11)) (.var 13))) (.mul (.mul (.neg (.num 604287616)) (.pow (.var 7) 3)) (.pow (.var 11) 3))) (.mul (.mul (.neg (.num 128977728)) (.pow (.var 7) 5)) (.var 11))))) (.mul (.mul (.mul (.var 2) (.pow (.var 3) 2)) (.mul (.pow (.var 3) 2) (.var 5))) (.add (.add (.add (.add (.add (.mul (.mul (.num 32648560) (.var 7)) (.pow (.var 13) 2)) (.mul (.mul (.mul (.neg (.num 431927024)) (.var 7)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.num 4630969184) (.var 7)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 34176496)) (.pow (.var 7) 3)) (.var 13))) (.mul (.mul (.num 1644845248) (.pow (.var 7) 3)) (.pow (.var 11) 2))) (.mul (.num 35912032) (.pow (.var 7) 5))))) (.mul (.mul (.pow (.var 3) 3) (.pow (.var 3) 3)) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.num 42007168) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 195202820)) (.pow (.var 11) 4)) (.var 13))) (.mul (.num 350026748) (.pow (.var 11) 6))) (.mul (.mul (.num 9503928) (.pow (.var 7) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.num 158376656) (.pow (.var 7) 2)) (.pow (.var 11) 2)) (.var 13))) (.mul (.mul (.neg (.num 288042924)) (.pow (.var 7) 2)) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 3913260)) (.pow (.var 7) 4)) (.var 13))) (.mul (.mul (.num 99621012) (.pow (.var 7) 4)) (.pow (.var 11) 2))) (.mul (.num 7337276) (.pow (.var 7) 6))))) (.mul (.mul (.pow (.var 3) 3) (.mul (.pow (.var 3) 2) (.var 5))) (.add (.add (.add (.add (.add (.mul (.mul (.num 34630448) (.var 11)) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 866336944)) (.pow (.var 11) 3)) (.var 13))) (.mul (.num 2456583392) (.pow (.var 11) 5))) (.mul (.mul (.mul (.neg (.num 79914928)) (.pow (.var 7) 2)) (.var 11)) (.var 13))) (.mul (.mul (.neg (.num 867568704)) (.pow (.var 7) 2)) (.pow (.var 11) 3))) (.mul (.mul (.neg (.num 302116128)) (.pow (.var 7) 4)) (.var 11))))) (.mul (.mul (.mul (.pow (.var 3) 2) (.var 5)) (.mul (.pow (.var 3) 2) (.var 5))) (.add (.add (.add (.add (.add (.mul (.num 22242264) (.pow (.var 13) 2)) (.mul (.mul (.neg (.num 426836672)) (.pow (.var 11) 2)) (.var 13))) (.mul (.num 4706076928) (.pow (.var 11) 4))) (.mul (.mul (.neg (.num 47255296)) (.pow (.var 7) 2)) (.var 13))) (.mul (.mul (.num 1850729088) (.pow (.var 7) 2)) (.pow (.var 11) 2))) (.mul (.num 62268928) (.pow (.var 7) 4)))))
def rank_evalB : Cert.E := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.num 2917616768) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 4)) (.pow (.var 5) 2)) (.mul (.mul (.num 3022035968) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 5)) (.var 5))) (.mul (.num 730353408) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 6))) (.mul (.mul (.mul (.mul (.neg (.num 379581376)) (.add (.pow (.var 2) 2) (.pow (.var 3) 2))) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 2)) (.var 13)) (.pow (.var 5) 2))) (.mul (.mul (.mul (.mul (.neg (.num 786422016)) (.add (.pow (.var 2) 2) (.pow (.var 3) 2))) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 3)) (.var 13)) (.var 5))) (.mul (.mul (.mul (.neg (.num 357492736)) (.add (.pow (.var 2) 2) (.pow (.var 3) 2))) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 4)) (.var 13))) (.mul (.mul (.mul (.mul (.num 1726191232) (.add (.pow (.var 2) 2) (.pow (.var 3) 2))) (.add (.pow (.var 7) 2) (.pow (.var 11) 2))) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 2)) (.pow (.var 5) 2))) (.mul (.mul (.mul (.mul (.neg (.num 263336448)) (.add (.pow (.var 2) 2) (.pow (.var 3) 2))) (.add (.pow (.var 7) 2) (.pow (.var 11) 2))) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 3)) (.var 5))) (.mul (.mul (.mul (.neg (.num 465273120)) (.add (.pow (.var 2) 2) (.pow (.var 3) 2))) (.add (.pow (.var 7) 2) (.pow (.var 11) 2))) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 4))) (.mul (.mul (.mul (.num 22242264) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.pow (.var 13) 2)) (.pow (.var 5) 2))) (.mul (.mul (.mul (.mul (.num 34630448) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11)))) (.pow (.var 13) 2)) (.var 5))) (.mul (.mul (.mul (.num 32503240) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.mul (.neg (.num 47255296)) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.add (.pow (.var 7) 2) (.pow (.var 11) 2))) (.var 13)) (.pow (.var 5) 2))) (.mul (.mul (.mul (.mul (.mul (.neg (.num 79914928)) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.add (.pow (.var 7) 2) (.pow (.var 11) 2))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11)))) (.var 13)) (.var 5))) (.mul (.mul (.mul (.mul (.num 166203176) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.add (.pow (.var 7) 2) (.pow (.var 11) 2))) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 2)) (.var 13))) (.mul (.mul (.mul (.num 62268928) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.pow (.add (.pow (.var 7) 2) (.pow (.var 11) 2)) 2)) (.pow (.var 5) 2))) (.mul (.mul (.mul (.mul (.neg (.num 302116128)) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.pow (.add (.pow (.var 7) 2) (.pow (.var 11) 2)) 2)) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11)))) (.var 5))) (.mul (.mul (.mul (.num 77609184) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 2)) (.pow (.add (.pow (.var 7) 2) (.pow (.var 11) 2)) 2)) (.pow (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 11))) 2))) (.mul (.mul (.mul (.num 9503928) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 3)) (.add (.pow (.var 7) 2) (.pow (.var 11) 2))) (.pow (.var 13) 2))) (.mul (.mul (.mul (.neg (.num 3913260)) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 3)) (.pow (.add (.pow (.var 7) 2) (.pow (.var 11) 2)) 2)) (.var 13))) (.mul (.mul (.num 7337276) (.pow (.add (.pow (.var 2) 2) (.pow (.var 3) 2)) 3)) (.pow (.add (.pow (.var 7) 2) (.pow (.var 11) 2)) 3)))
theorem rank_evalCheck : Cert.norm rank_evalA = Cert.norm rank_evalB := by decide +kernel
theorem rank_eval (s t d z w y : ℝ) : gp (s^3) (s^2*t) (s^2*d) (2*s^2*t) (2*s*t^2) (2*s*t*d) (s*t^2) (t^3) (t^2*d) z w y = ker (s^2+t^2) (z^2+w^2) (s*z+t*w) y d := by
  let V0 := fun i : ℕ => if i = 2 then s else if i = 3 then t else if i = 5 then d else if i = 7 then z else if i = 11 then w else if i = 13 then y else (0:ℝ)
  have pv2 : Cert.mon V0 2 = s := by rw [Cert.mon_prime _ _ (by decide)]; rfl
  have pv3 : Cert.mon V0 3 = t := by rw [Cert.mon_prime _ _ (by decide)]; rfl
  have pv5 : Cert.mon V0 5 = d := by rw [Cert.mon_prime _ _ (by decide)]; rfl
  have pv7 : Cert.mon V0 7 = z := by rw [Cert.mon_prime _ _ (by decide)]; rfl
  have pv11 : Cert.mon V0 11 = w := by rw [Cert.mon_prime _ _ (by decide)]; rfl
  have pv13 : Cert.mon V0 13 = y := by rw [Cert.mon_prime _ _ (by decide)]; rfl
  rw [← pv2, ← pv3, ← pv5, ← pv7, ← pv11, ← pv13]
  exact Cert.sound V0 _ _ rank_evalCheck

end Plane
end ConvexSextic46
end
end PartKern

section PartQ
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

abbrev W3 := Fin 3 → ℝ
def pureQ (a : W3) : V := ![0,a 0,a 1,a 2]
def prodQ (a b : V) : V :=
  ![a 0*b 0-a 1*b 1-a 2*b 2-a 3*b 3,
    a 0*b 1+a 1*b 0+a 2*b 3-a 3*b 2,
    a 0*b 2-a 1*b 3+a 2*b 0+a 3*b 1,
    a 0*b 3+a 1*b 2-a 2*b 1+a 3*b 0]
def ii : V := ![0,1,0,0]
def ident : V := ![1,0,0,0]
lemma assocQ (x y z : V) : prodQ (prodQ x y) z = prodQ x (prodQ y z) := by
  ext i; fin_cases i <;> simp [prodQ] <;> ring

lemma leftQ (a x y : V) : prodQ a x ⬝ᵥ prodQ a y = (a ⬝ᵥ a)*(x ⬝ᵥ y) := by
  simp [prodQ,dotProduct,Fin.sum_univ_succ]; ring

lemma rightQ (a x y : V) : prodQ x a ⬝ᵥ prodQ y a = (a ⬝ᵥ a)*(x ⬝ᵥ y) := by
  simp [prodQ,dotProduct,Fin.sum_univ_succ]; ring

lemma smulQ (a : ℝ) (x y : V) : prodQ (a • x) y = a • prodQ x y := by
  ext i; fin_cases i <;> simp [prodQ] <;> ring
lemma smulQ' (a : ℝ) (x y : V) : prodQ x (a • y) = a • prodQ x y := by
  ext i; fin_cases i <;> simp [prodQ] <;> ring

lemma inter (s : W3) (h : s ⬝ᵥ s = 1) :
    ∃ a : V, a ⬝ᵥ a = 1 ∧ prodQ a (pureQ s) = prodQ ii a := by
  simp [dotProduct, Fin.sum_univ_succ] at h
  let b : V := ![1+s 0,0,s 2,-s 1]
  have he : prodQ b (pureQ s) = prodQ ii b := by
    ext i; fin_cases i <;> simp [prodQ,b,pureQ,ii] <;> nlinarith
  have nn : 0 ≤ b ⬝ᵥ b := sum_nonneg (s := univ) (f := fun i => b i * b i)
    (fun i _ => mul_self_nonneg _)
  rcases nn.eq_or_lt with hb | hb
  · simp [dotProduct, b, Fin.sum_univ_succ] at hb
    have h0 : s 0 = -1 := by nlinarith [sq_nonneg (s 1),sq_nonneg (s 2)]
    have h1 : s 1 = 0 := by nlinarith [sq_nonneg (s 2)]
    have h2 : s 2 = 0 := by nlinarith
    refine ⟨![0,0,1,0], by norm_num [dotProduct, Fin.sum_univ_succ], ?_⟩
    ext i; fin_cases i <;> norm_num [prodQ, pureQ, ii, h0,h1,h2]
  · refine ⟨(Real.sqrt (b ⬝ᵥ b))⁻¹ • b, ?_, ?_⟩
    · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
        ← mul_inv, Real.mul_self_sqrt hb.le, inv_mul_cancel₀ hb.ne']
    · rw [smulQ, smulQ', he]

def barQ (x : V) : V := ![x 0,-x 1,-x 2,-x 3]
lemma right_inter (s : W3) (h : s ⬝ᵥ s = 1) :
    ∃ a : V, a ⬝ᵥ a = 1 ∧ prodQ (pureQ s) a = prodQ a ii := by
  obtain ⟨a,ha,he⟩ := inter s h
  refine ⟨barQ a, ?_, ?_⟩
  · simpa [dotProduct,barQ, Fin.sum_univ_succ] using ha
  have ee (i : Fin 4) := congrFun he i
  have h0 := ee 0
  have h1 := ee 1
  have h2 := ee 2
  have h3 := ee 3
  simp [prodQ,pureQ,ii] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp [prodQ,pureQ,barQ,ii] <;> linarith

def rot (a b : V) : V →ₗ[ℝ] V where
  toFun x := prodQ (prodQ a x) b
  map_add' := by
    have hx (u v w : V) : prodQ u (v+w) = prodQ u v + prodQ u w := by
      ext i; fin_cases i <;> simp [prodQ] <;> ring
    have hy (u v w : V) : prodQ (v+w) u = prodQ v u + prodQ w u := by
      ext i; fin_cases i <;> simp [prodQ] <;> ring
    intro x y; rw [hx,hy]
  map_smul' := by intros; rw [smulQ',smulQ]; rfl

def reflQ (s t : W3) (x : V) := prodQ (prodQ (pureQ s) x) (pureQ t)
def lp (x y : V) := x 0*y 0 + x 1*y 1
def rp (x y : V) := x 2*y 2 + x 3*y 3

theorem frame (s t : W3) (hs : s ⬝ᵥ s = 1) (ht : t ⬝ᵥ t = 1) :
    ∃ Q : V →ₗ[ℝ] V, ∀ x y : V,
      lp (Q x) (Q y) = ((x ⬝ᵥ y) - (reflQ s t x ⬝ᵥ y))/2 ∧
      rp (Q x) (Q y) = ((x ⬝ᵥ y) + (reflQ s t x ⬝ᵥ y))/2 := by
  obtain ⟨a,ha,hx⟩ := inter s hs
  obtain ⟨b,hb,hy⟩ := right_inter t ht
  let Q := rot a b
  have hq (x y : V) : Q x ⬝ᵥ Q y = x ⬝ᵥ y := by
    change prodQ (prodQ a x) b ⬝ᵥ prodQ (prodQ a y) b = _
    rw [rightQ,leftQ,ha,hb,one_mul,one_mul]
  have hJ (x : V) : Q (reflQ s t x) = prodQ (prodQ ii (Q x)) ii := by
    change prodQ (prodQ a (prodQ (prodQ (pureQ s) x) (pureQ t))) b =
      prodQ (prodQ ii (prodQ (prodQ a x) b)) ii
    rw [assocQ a, assocQ (prodQ (pureQ s) x), hy, ← assocQ a, ← assocQ a, hx]
    simp only [assocQ]
  refine ⟨Q, fun x y => ?_⟩
  rw [← hq x y, ← hq (reflQ s t x) y, hJ]
  generalize Q x = u
  generalize Q y = v
  simp only [lp, rp, prodQ, ii, dotProduct, Fin.sum_univ_succ]
  norm_num
  constructor <;> ring

end Plane
end ConvexSextic46
end
end PartQ

section PartGeom
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

def phi (x y : V) : W3 := ![-x 1*y 0+x 0*y 1-x 3*y 2+x 2*y 3,
    -x 2*y 0+x 3*y 1+x 0*y 2-x 1*y 3, -x 3*y 0-x 2*y 1+x 1*y 2+x 0*y 3]
def psi (x y : V) : W3 := ![-x 1*y 0+x 0*y 1+x 3*y 2-x 2*y 3,
    -x 2*y 0-x 3*y 1+x 0*y 2+x 1*y 3, -x 3*y 0+x 2*y 1-x 1*y 2+x 0*y 3]
def J (t : W3) (x : V) : V := prodQ x (pureQ t)
def H (t : W3) (x y : V) := phi (J t x) y

lemma phi_id (v x y : V) : phi v x ⬝ᵥ phi v y =
    (v ⬝ᵥ v) * (x ⬝ᵥ y) - (v ⬝ᵥ x) * (v ⬝ᵥ y) := by
  simp [phi,dotProduct,Fin.sum_univ_succ]; ring
lemma psi_id (x y : V) : psi x y ⬝ᵥ psi x y = (x ⬝ᵥ x)*(y ⬝ᵥ y) - (x ⬝ᵥ y)^2 := by
  simp [psi,dotProduct,Fin.sum_univ_succ]; ring
lemma J_dot (t : W3) (x y : V) : J t x ⬝ᵥ y = t ⬝ᵥ psi x y := by
  simp [J,prodQ,pureQ,psi,dotProduct,Fin.sum_univ_succ]; ring
lemma J_zero (t : W3) (x : V) : J t x ⬝ᵥ x = 0 := by
  rw [J_dot]; simp [psi,dotProduct,Fin.sum_univ_succ]; ring
lemma H_spec (s t : W3) (x y : V) : reflQ s t x ⬝ᵥ y = s ⬝ᵥ H t x y := by
  rw [reflQ, assocQ]
  change prodQ (pureQ s) (J t x) ⬝ᵥ y = s ⬝ᵥ phi (J t x) y
  generalize J t x = z
  simp [prodQ,pureQ,phi,dotProduct,Fin.sum_univ_succ]; ring
lemma H_sym (t : W3) (x y : V) : H t x y = H t y x := by
  ext i
  fin_cases i <;> simp [H,phi,J,pureQ,prodQ] <;> ring
lemma H_add (t : W3) (x y z : V) : H t x (y+z) = H t x y + H t x z := by
  ext i
  fin_cases i <;> simp [H,phi] <;> ring
lemma H_pair (t : W3) (ht : t ⬝ᵥ t = 1) (x y z : V) : H t x y ⬝ᵥ H t x z =
    (x ⬝ᵥ x)*(y ⬝ᵥ z) - (J t x ⬝ᵥ y)*(J t x ⬝ᵥ z) := by
  have he : J t x ⬝ᵥ J t x = x ⬝ᵥ x := by
    have hh : pureQ t ⬝ᵥ pureQ t = 1 := by simpa [pureQ,dotProduct, Fin.sum_univ_succ] using ht
    rw [J,rightQ,hh,one_mul]
  rw [H,H,phi_id,he]
lemma H_mixed (t : W3) (ht : t ⬝ᵥ t = 1) (x y : V) :
    H t x x ⬝ᵥ H t y y = 2 * (x ⬝ᵥ y)^2 - (x ⬝ᵥ x)*(y ⬝ᵥ y) + 2*(t ⬝ᵥ psi x y)^2 := by
  have e := H_pair t ht (x+y) (x+y) (x+y)
  rw [J_zero,H_add,H_sym t (x+y) x,H_sym t (x+y) y,H_add,H_add,H_sym t y x] at e
  simp only [add_dotProduct, dotProduct_add] at e
  have a := H_pair t ht x x x
  have b := H_pair t ht y y y
  have c := H_pair t ht x x y
  have d := H_pair t ht y x y
  have f := H_pair t ht x y y
  rw [H_sym t y x] at d
  rw [J_dot] at f
  rw [dotProduct_comm y x, dotProduct_comm (H t x y) (H t x x),
    dotProduct_comm (H t y y) (H t x y),dotProduct_comm (H t y y) (H t x x)] at e
  simp only [J_zero] at a b c d
  linarith

end Plane
end ConvexSextic46
end
end PartGeom

section PartAv
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

def s3 : Fin 13 → W3 := ![![1,0,0],
 ![0,1,0],
 ![0,0,1],
 ![Real.sqrt 2 / 2,Real.sqrt 2 / 2,0],
 ![Real.sqrt 2 / 2,-Real.sqrt 2 / 2,0],
 ![Real.sqrt 2 / 2,0,Real.sqrt 2 / 2],
 ![Real.sqrt 2 / 2,0,-Real.sqrt 2 / 2],
 ![0,Real.sqrt 2 / 2,Real.sqrt 2 / 2],
 ![0,Real.sqrt 2 / 2,-Real.sqrt 2 / 2],
 ![Real.sqrt 3 / 3,Real.sqrt 3 / 3,Real.sqrt 3 / 3],
 ![Real.sqrt 3 / 3,Real.sqrt 3 / 3,-Real.sqrt 3 / 3],
 ![Real.sqrt 3 / 3,-Real.sqrt 3 / 3,Real.sqrt 3 / 3],
 ![Real.sqrt 3 / 3,-Real.sqrt 3 / 3,-Real.sqrt 3 / 3]]
def w3 (i : Fin 13) : ℝ := if i.val < 3 then 40 else if i.val < 9 then 32 else 27
def ave (f : W3 → ℝ) : ℝ := (∑ i, w3 i * (f (s3 i) + f (-s3 i))) / 840

lemma S3unit (i : Fin 13) : s3 i ⬝ᵥ s3 i = 1 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases i <;> norm_num [s3,dotProduct,Fin.sum_univ_succ] <;> nlinarith

lemma aveGood (F : W3 → V → ℝ) (h : ∀ s : W3, s ⬝ᵥ s = 1 → Good (F s)) :
    Good fun x => ave (fun s => F s x) := by
  have hn (i : Fin 13) : 0 ≤ w3 i := by unfold w3; split_ifs <;> norm_num
  have hh (i : Fin 13) := Good.mul (hn i) ((h _ (S3unit i)).add (h (-s3 i) (by
    rw [neg_dotProduct,dotProduct_neg,neg_neg,S3unit])))
  simpa only [ave,div_eq_inv_mul] using Good.mul
    (show (0:ℝ) ≤ 840⁻¹ by norm_num) (Good.sum _ hh)

lemma ave_one : ave (fun _ => 1) = 1 := by
  norm_num [ave, w3, Fin.sum_univ_succ]

lemma ave_neg (f : W3 → ℝ) (hf : ∀ s, f (-s) = -f s) : ave f = 0 := by
  simp only [ave,hf,add_neg_cancel,mul_zero,sum_const_zero,zero_div]

lemma two_proj (a : W3) : ave (fun s => (s ⬝ᵥ a)^2) = (a ⬝ᵥ a)/3 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp only [ave,neg_dotProduct,neg_sq]
  norm_num [w3,Fin.sum_univ_succ,s3,dotProduct]
  ring_nf
  rw [h2,h3]; ring

end Plane
end ConvexSextic46
end
end PartAv

section PartAct
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

abbrev Space := Binary.FunR
abbrev Act := Space →ₗ[ℝ] (V → ℝ)
def atom (a : Fin 3 → V) : Space := fun y => bval a 1 y.1 y.2 ^ 2
def ray (u : V) : Space := fun y => (u 0 + y.1*u 1)^4 * (y.2 ⬝ᵥ u)^2
def respond (u x : V) := ker (lp u u) (lp x x) (lp u x) (rp x x) (rp u x)
def Positive (T : Act) := ∀ a, Good (T (atom a))
def Matches (T : Act) := ∀ u x, T (ray u) x = respond u x

def adj (Q : V →ₗ[ℝ] V) (v : V) : V := fun i => v ⬝ᵥ Q (axis i)

lemma duality (Q : V →ₗ[ℝ] V) (v u : V) : adj Q v ⬝ᵥ u = v ⬝ᵥ Q u := by
  have he : (∑ i : I, u i • axis i) = u := by
    ext i
    simp [axis,Finset.sum_apply,Pi.single_apply]
  calc
    _ = v ⬝ᵥ Q (∑ i : I, u i • axis i) := by
      simp only [adj, dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [he]

def sectionOp (Q : V →ₗ[ℝ] V) (p : P) : Space := fun y =>
    eval (plane (adj Q (axis 0)) (adj Q (axis 1)) 1 y.1) (hess p (adj Q y.2))
def op (T : Act) (Q : V →ₗ[ℝ] V) (x : V) : P →ₗ[ℝ] ℝ where
  toFun p := T (sectionOp Q p) (Q x)
  map_add' := by
    intro p q
    have he : sectionOp Q (p+q) = sectionOp Q p + sectionOp Q q := by
      ext y; simp only [sectionOp,hess,dir_add,map_add,Pi.add_apply]
    rw [he,map_add,Pi.add_apply]
  map_smul' := by
    intro c p
    have he : sectionOp Q (c • p) = c • sectionOp Q p := by
      ext y
      rw [← C_mul']
      simp only [sectionOp,hess,dir_C,map_mul,eval_C,Pi.smul_apply,smul_eq_mul]
    rw [he,map_smul,Pi.smul_apply]; rfl

lemma op_good {T : Act} (hg : Positive T) (Q : V →ₗ[ℝ] V)
    (p : P) (hp : p.IsHomogeneous 6) (hn : ∀ x v, 0 ≤ eval x (hess p v)) :
    Good (fun x => op T Q x p) := by
  obtain ⟨n,A,ha⟩ := Binary.binary_factor p hp hn (adj Q (axis 0)) (adj Q (axis 1))
  have he : sectionOp Q p = ∑ k, atom (fun i => Q (A k i)) := by
    ext y
    simp only [sectionOp,ha,Finset.sum_apply,atom,bval]
    refine sum_congr rfl fun k _ => ?_
    have h (a : V) : a ⬝ᵥ adj Q y.2 = Q a ⬝ᵥ y.2 := by
      rw [dotProduct_comm,duality,dotProduct_comm]
    simp only [h]
  change Good (fun x => T (sectionOp Q p) (Q x))
  rw [he,map_sum]
  simp only [Finset.sum_apply]
  exact Good.sum _ fun k => (hg _).comp Q

lemma op_eval {T : Act} (hm : Matches T) (Q : V →ₗ[ℝ] V) (u x : V) :
    op T Q x (form u^6) = 30 * respond (Q u) (Q x) := by
  have he : sectionOp Q (form u^6) = (30:ℝ) • ray (Q u) := by
    ext y
    simp only [sectionOp, pure_hessian, plane, add_dotProduct, smul_dotProduct, duality,
      axis, single_dotProduct, smul_eq_mul, one_mul, Pi.smul_apply, ray, mul_assoc]
  change T (sectionOp Q (form u^6)) (Q x) = _
  rw [he,map_smul,Pi.smul_apply,smul_eq_mul,hm]

def totalAve (F : W3 → P →ₗ[ℝ] ℝ) : P →ₗ[ℝ] ℝ where
  toFun p := ave (fun s => F s p)
  map_add' := by
    intro p q
    simp only [ave,map_add]
    simp_rw [show ∀ i, (F (s3 i) p + F (s3 i) q) + (F (-s3 i) p + F (-s3 i) q)
      = (F (s3 i) p + F (-s3 i) p) + (F (s3 i) q + F (-s3 i) q) from fun _ => by ring]
    simp only [mul_add,sum_add_distrib,add_div]
  map_smul' := by
    intro c p
    simp only [ave,map_smul, RingHom.id_apply, smul_eq_mul, ← mul_add]
    rw [← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

def probeL (x : V) : P →ₗ[ℝ] ℝ where
  toFun p := probe p x
  map_add' := fun p q => probe_lin p q x
  map_smul' := by intro c p; rw [← C_mul',probe_C]; rfl

def momentBody (U X D a b c : ℝ) : ℝ :=
  30 * ker ((U-a)/2) ((X-b)/2) ((D-c)/2) ((X+b)/2) ((D+c)/2)

def momentGoal (U X D : ℝ) : ℝ :=
  64*73131075*D^6 - 3920560*(U*X)^3 - 176566804*(U*X)^2*(4*D^2-U*X)
def AverageIdentity : Prop := ∀ u x : V,
  ave (fun t => ave (fun s => momentBody (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x)
    (s ⬝ᵥ H t u u) (s ⬝ᵥ H t x x) (s ⬝ᵥ H t u x))) = momentGoal (u ⬝ᵥ u) (x ⬝ᵥ x) (u ⬝ᵥ x)

lemma ave_congr {f g : W3 → ℝ} (h : ∀ s, s ⬝ᵥ s = 1 → f s = g s) : ave f = ave g := by
  unfold ave
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [h _ (S3unit i), h (-s3 i) (by rw [neg_dotProduct,dotProduct_neg,neg_neg,S3unit])]

theorem balanced_plane (T : Act) (hg : Positive T) (hm : Matches T) (ha : AverageIdentity)
    (p : P) (hp : p.IsHomogeneous 6) (hb : Balanced p)
    (hn : ∀ x v : V, 0 ≤ eval x (hess p v)) : IsSOS46 (corrected p) := by
  classical
  have hf0 (s t : W3) : ∃ Q : V →ₗ[ℝ] V, s ⬝ᵥ s = 1 → t ⬝ᵥ t = 1 → ∀ x y : V,
      lp (Q x) (Q y) = ((x ⬝ᵥ y) - (reflQ s t x ⬝ᵥ y))/2 ∧
      rp (Q x) (Q y) = ((x ⬝ᵥ y) + (reflQ s t x ⬝ᵥ y))/2 := by
    by_cases hs : s ⬝ᵥ s = 1
    · by_cases ht : t ⬝ᵥ t = 1
      · obtain ⟨Q,hQ⟩ := frame s t hs ht
        exact ⟨Q,fun _ _ => hQ⟩
      · exact ⟨0,fun _ h => (ht h).elim⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose Q hQ using hf0
  let L (x : V) := totalAve (fun t => totalAve (fun s => op T (Q s t) x))
  have hL (x u : V) : L x (form u ^6) = probeL x (form u ^6) := by
    change ave (fun t => ave (fun s => op T (Q s t) x (form u^6))) = probe (form u^6) x
    rw [probe_pure, dotProduct_comm x u]
    refine Eq.trans ?_ (ha u x)
    refine ave_congr fun t ht => ave_congr fun s hs => ?_
    rw [op_eval hm,respond,(hQ s t hs ht u u).1, (hQ s t hs ht x x).1,
      (hQ s t hs ht u x).1,(hQ s t hs ht x x).2,(hQ s t hs ht u x).2]
    simp only [H_spec,momentBody]
  have he (x : V) : L x p = 64 * eval x (corrected p) := by
    have hK : ∀ g : P, g.IsHomogeneous 1 → (L x - probeL x) (g^6) = 0 := by
      intro g h
      obtain ⟨u,rfl⟩ := form_exists g h
      rw [LinearMap.sub_apply,hL,sub_self]
    have hh := powers_span _ 6 hK p hp
    rw [LinearMap.sub_apply, sub_eq_zero] at hh
    rw [hh]
    change probe p x = _
    rw [probe, balanced_score hp hb, sub_self, mul_zero, sub_zero]
  have hgood : Good fun x => L x p := by
    exact aveGood (fun t x => ave fun s => op T (Q s t) x p)
      (fun t _ => aveGood (fun s x => op T (Q s t) x p) (fun s _ => op_good hg _ p hp hn))
  apply Good.finish
  simpa only [he, ← mul_assoc, show (1/64:ℝ)*64 = 1 by norm_num, one_mul]
    using Good.mul (show (0:ℝ) ≤ 1/64 by norm_num) hgood

theorem via_plane (T : Act) (hg : Positive T) (hm : Matches T) (ha : AverageIdentity)
    (f : P) (hf : f.IsHomogeneous 6) (hc : ConvexOn ℝ Set.univ fun x : V => eval x f) :
    IsSOS46 f :=
  reduction (balanced_plane T hg hm ha) f hf hc

end Plane
end ConvexSextic46
end
end PartAct

section PartInterp
open MvPolynomial Finset
noncomputable section
namespace ConvexSextic46
namespace Plane

def coeff (r : Fin 5) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ![F 0, (8*F 1-8*F (-1)-F 2+F (-2))/12,
    (16*F 1+16*F (-1)-F 2-F (-2)-30*F 0)/24,
    (F 2-F (-2)-2*F 1+2*F (-1))/12,
    (F 2+F (-2)-4*F 1-4*F (-1)+6*F 0)/24] r
  map_add' := by intro f g; fin_cases r <;> norm_num <;> ring
  map_smul' := by intro a f; fin_cases r <;> norm_num <;> ring

def bil (v w : V) : Space →ₗ[ℝ] (ℝ → ℝ) where
  toFun F := fun t => (F (t,v+w) - F (t,v) - F (t,w))/2
  map_add' := by intro f g; ext; simp; ring
  map_smul' := by intro a f; ext; simp; ring

def mix (r : Fin 5) (a b c u v w : ℝ) : ℝ :=
  ![a*u, a*v+b*u, a*w+b*v+c*u, b*w+c*v, c*w] r
lemma interpolate (r : Fin 5) (a b c u v w : ℝ) :
    coeff r (fun t => (a + t*b + t^2*c) * (u + t*v + t^2*w)) = mix r a b c u v w := by
  fin_cases r <;> norm_num [coeff, mix] <;> ring

lemma bil_atom (v w : V) (A : Fin 3 → V) :
    bil v w (atom A) = fun t =>
      (A 0 ⬝ᵥ v + t * (A 1 ⬝ᵥ v) + t^2 * (A 2 ⬝ᵥ v)) *
      (A 0 ⬝ᵥ w + t * (A 1 ⬝ᵥ w) + t^2 * (A 2 ⬝ᵥ w)) := by
  ext t
  simp [bil,atom,bval,dotProduct_add]
  ring

def e3 (x : V) : Fin 3 → V := ![axis 0, axis 1, yy x]
def sampleCoeff (x : V) (r : Fin 5) (i j : Fin 3) : Space →ₗ[ℝ] ℝ :=
  (coeff r).comp (bil (e3 x i) (e3 x j))

set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option linter.unusedVariables false in
def ic000 (z w y : ℝ) : ℝ := (9503928*w^2*y^2 + (-3913260)*w^4*y + 7337276*w^6 + 42007168*z^2*y^2 + 158376656*z^2*w^2*y + 99621012*z^2*w^4 + (-195202820)*z^4*y + (-288042924)*z^4*w^2 + 350026748*z^6)
set_option linter.unusedVariables false in
def ic001 (z w y : ℝ) : ℝ := ((-37182544)*z*w*y^2 + 32593200*z*w^3*y + (-128977728)*z*w^5 + (-652874320)*z^3*w*y + (-604287616)*z^3*w^3 + 985396928*z^5*w)
set_option linter.unusedVariables false in
def ic002 (z w y : ℝ) : ℝ := (34630448*z*y^2 + (-79914928)*z*w^2*y + (-302116128)*z*w^4 + (-866336944)*z^3*y + (-867568704)*z^3*w^2 + 2456583392*z^5)
set_option linter.unusedVariables false in
def ic011 (z w y : ℝ) : ℝ := (18382288*w^2*y^2 + (-10372388)*w^4*y + 7680508*w^6 + 87774664*z^2*y^2 + (-188852336)*z^2*w^2*y + 374516628*z^2*w^4 + 149494836*z^4*y + 1337404180*z^4*w^2 + 240214652*z^6)
set_option linter.unusedVariables false in
def ic012 (z w y : ℝ) : ℝ := (32648560*w*y^2 + (-34176496)*w^3*y + 35912032*w^5 + (-431927024)*z^2*w*y + 1644845248*z^2*w^3 + 4630969184*z^4*w)
set_option linter.unusedVariables false in
def ic022 (z w y : ℝ) : ℝ := (22242264*y^2 + (-47255296)*w^2*y + 62268928*w^4 + (-426836672)*z^2*y + 1850729088*z^2*w^2 + 4706076928*z^4)
set_option linter.unusedVariables false in
def ic100 (z w y : ℝ) : ℝ := (25547256*z*w*y^2 + 74953288*z*w^3*y + 71049024*z*w^5 + (-111172568)*z^3*w*y + (-236592032)*z^3*w^3 + 422712352*z^5*w)
set_option linter.unusedVariables false in
def ic101 (z w y : ℝ) : ℝ := ((-13734816)*w^2*y^2 + 11377864*w^4*y + (-32416048)*w^6 + (-13588112)*z^2*y^2 + (-340486144)*z^2*w^2*y + (-429441360)*z^2*w^4 + (-9130248)*z^4*y + 872238320*z^4*w^2 + (-191443184)*z^6)
set_option linter.unusedVariables false in
def ic102 (z w y : ℝ) : ℝ := (495472*w*y^2 + (-11434608)*w^3*y + (-84507040)*w^5 + (-501813488)*z^2*w*y + (-759771712)*z^2*w^3 + 2346771296*z^4*w)
set_option linter.unusedVariables false in
def ic111 (z w y : ℝ) : ℝ := (25400552*z*w*y^2 + (-75905480)*z*w^3*y + 143493120*z*w^5 + 80702424*z^3*w*y + 811815648*z^3*w^3 + (-62030880)*z^5*w)
set_option linter.unusedVariables false in
def ic112 (z w y : ℝ) : ℝ := (495472*z*y^2 + (-210309872)*z*w^2*y + 702003552*z*w^4 + (-108602480)*z^3*y + 3180443072*z^3*w^2 + (-543596448)*z^5)
set_option linter.unusedVariables false in
def ic122 (z w y : ℝ) : ℝ := ((-189790688)*z*w*y + 863095616*z*w^3 + 3780712384*z^3*w)
set_option linter.unusedVariables false in
def ic200 (z w y : ℝ) : ℝ := (16262000*w^2*y^2 + 19887388*w^4*y + 36934116*w^6 + 10016008*z^2*y^2 + (-19838256)*z^2*w^2*y + (-178652948)*z^2*w^4 + (-24966668)*z^4*y + 554352204*z^4*w^2 + 39585860*z^6)
set_option linter.unusedVariables false in
def ic201 (z w y : ℝ) : ℝ := ((-12198576)*z*w*y^2 + (-130724336)*z*w^3*y + (-312750784)*z*w^5 + (-130724336)*z^3*w*y + 835205248*z^3*w^3 + (-312750784)*z^5*w)
set_option linter.unusedVariables false in
def ic202 (z w y : ℝ) : ℝ := (11213168*z*y^2 + (-279642736)*z*w^2*y + (-700375968)*z*w^4 + (-85306992)*z^3*y + 2539462848*z^3*w^2 + 217802848*z^5)
set_option linter.unusedVariables false in
def ic211 (z w y : ℝ) : ℝ := (10016008*w^2*y^2 + (-24966668)*w^4*y + 39585860*w^6 + 16262000*z^2*y^2 + (-19838256)*z^2*w^2*y + 554352204*z^2*w^4 + 19887388*z^4*y + (-178652948)*z^4*w^2 + 36934116*z^6)
set_option linter.unusedVariables false in
def ic212 (z w y : ℝ) : ℝ := (11213168*w*y^2 + (-85306992)*w^3*y + 217802848*w^5 + (-279642736)*z^2*w*y + 2539462848*z^2*w^3 + (-700375968)*z^4*w)
set_option linter.unusedVariables false in
def ic222 (z w y : ℝ) : ℝ := (7414088*y^2 + (-79015328)*w^2*y + 308454848*w^4 + (-79015328)*z^2*y + 3534526464*z^2*w^2 + 308454848*z^4)
set_option linter.unusedVariables false in
def ic300 (z w y : ℝ) : ℝ := (25400552*z*w*y^2 + 80702424*z*w^3*y + (-62030880)*z*w^5 + (-75905480)*z^3*w*y + 811815648*z^3*w^3 + 143493120*z^5*w)
set_option linter.unusedVariables false in
def ic301 (z w y : ℝ) : ℝ := ((-13588112)*w^2*y^2 + (-9130248)*w^4*y + (-191443184)*w^6 + (-13734816)*z^2*y^2 + (-340486144)*z^2*w^2*y + 872238320*z^2*w^4 + 11377864*z^4*y + (-429441360)*z^4*w^2 + (-32416048)*z^6)
set_option linter.unusedVariables false in
def ic302 (z w y : ℝ) : ℝ := (495472*w*y^2 + (-108602480)*w^3*y + (-543596448)*w^5 + (-210309872)*z^2*w*y + 3180443072*z^2*w^3 + 702003552*z^4*w)
set_option linter.unusedVariables false in
def ic311 (z w y : ℝ) : ℝ := (25547256*z*w*y^2 + (-111172568)*z*w^3*y + 422712352*z*w^5 + 74953288*z^3*w*y + (-236592032)*z^3*w^3 + 71049024*z^5*w)
set_option linter.unusedVariables false in
def ic312 (z w y : ℝ) : ℝ := (495472*z*y^2 + (-501813488)*z*w^2*y + 2346771296*z*w^4 + (-11434608)*z^3*y + (-759771712)*z^3*w^2 + (-84507040)*z^5)
set_option linter.unusedVariables false in
def ic322 (z w y : ℝ) : ℝ := ((-189790688)*z*w*y + 3780712384*z*w^3 + 863095616*z^3*w)
set_option linter.unusedVariables false in
def ic400 (z w y : ℝ) : ℝ := (87774664*w^2*y^2 + 149494836*w^4*y + 240214652*w^6 + 18382288*z^2*y^2 + (-188852336)*z^2*w^2*y + 1337404180*z^2*w^4 + (-10372388)*z^4*y + 374516628*z^4*w^2 + 7680508*z^6)
set_option linter.unusedVariables false in
def ic401 (z w y : ℝ) : ℝ := ((-37182544)*z*w*y^2 + (-652874320)*z*w^3*y + 985396928*z*w^5 + 32593200*z^3*w*y + (-604287616)*z^3*w^3 + (-128977728)*z^5*w)
set_option linter.unusedVariables false in
def ic402 (z w y : ℝ) : ℝ := (32648560*z*y^2 + (-431927024)*z*w^2*y + 4630969184*z*w^4 + (-34176496)*z^3*y + 1644845248*z^3*w^2 + 35912032*z^5)
set_option linter.unusedVariables false in
def ic411 (z w y : ℝ) : ℝ := (42007168*w^2*y^2 + (-195202820)*w^4*y + 350026748*w^6 + 9503928*z^2*y^2 + 158376656*z^2*w^2*y + (-288042924)*z^2*w^4 + (-3913260)*z^4*y + 99621012*z^4*w^2 + 7337276*z^6)
set_option linter.unusedVariables false in
def ic412 (z w y : ℝ) : ℝ := (34630448*w*y^2 + (-866336944)*w^3*y + 2456583392*w^5 + (-79914928)*z^2*w*y + (-867568704)*z^2*w^3 + (-302116128)*z^4*w)
set_option linter.unusedVariables false in
def ic422 (z w y : ℝ) : ℝ := (22242264*y^2 + (-426836672)*w^2*y + 4706076928*w^4 + (-47255296)*z^2*y + 1850729088*z^2*w^2 + 62268928*z^4)
set_option linter.unusedVariables false in
def synth (x : V) : Space →ₗ[ℝ] ℝ :=
  let z := x 0
  let w := x 1
  let y := yz x
  ((ic000 z w y • sampleCoeff x 0 0 0) + (ic001 z w y • sampleCoeff x 0 0 1) + (ic002 z w y • sampleCoeff x 0 0 2) + (ic011 z w y • sampleCoeff x 0 1 1) + (ic012 z w y • sampleCoeff x 0 1 2) + (ic022 z w y • sampleCoeff x 0 2 2) + (ic100 z w y • sampleCoeff x 1 0 0) + (ic101 z w y • sampleCoeff x 1 0 1) + (ic102 z w y • sampleCoeff x 1 0 2) + (ic111 z w y • sampleCoeff x 1 1 1) + (ic112 z w y • sampleCoeff x 1 1 2) + (ic122 z w y • sampleCoeff x 1 2 2) + (ic200 z w y • sampleCoeff x 2 0 0) + (ic201 z w y • sampleCoeff x 2 0 1) + (ic202 z w y • sampleCoeff x 2 0 2) + (ic211 z w y • sampleCoeff x 2 1 1) + (ic212 z w y • sampleCoeff x 2 1 2) + (ic222 z w y • sampleCoeff x 2 2 2) + (ic300 z w y • sampleCoeff x 3 0 0) + (ic301 z w y • sampleCoeff x 3 0 1) + (ic302 z w y • sampleCoeff x 3 0 2) + (ic311 z w y • sampleCoeff x 3 1 1) + (ic312 z w y • sampleCoeff x 3 1 2) + (ic322 z w y • sampleCoeff x 3 2 2) + (ic400 z w y • sampleCoeff x 4 0 0) + (ic401 z w y • sampleCoeff x 4 0 1) + (ic402 z w y • sampleCoeff x 4 0 2) + (ic411 z w y • sampleCoeff x 4 1 1) + (ic412 z w y • sampleCoeff x 4 1 2) + (ic422 z w y • sampleCoeff x 4 2 2))

def baseOp : Act := LinearMap.pi synth

def gpAt (A : Fin 3 → V) (x : V) : ℝ :=
  gp (A 0 0) (A 0 1) (A 0 ⬝ᵥ yy x) (A 1 0) (A 1 1) (A 1 ⬝ᵥ yy x)
    (A 2 0) (A 2 1) (A 2 ⬝ᵥ yy x) (x 0) (x 1) (yz x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma base_atom (A : Fin 3 → V) (x : V) : baseOp (atom A) x = gpAt A x := by
  change synth x (atom A) = _
  simp only [synth, sampleCoeff, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, bil_atom, interpolate]
  simp only [show e3 x 0 = axis 0 from rfl, show e3 x 1 = axis 1 from rfl, show e3 x 2 = yy x from rfl, axis, dotProduct_single, mul_one]
  have hs (a b c d e f g : ℝ) (r : Fin 5) : a * mix r b c d e f g = mix r b c d e f g * a := mul_comm _ _
  simp only [hs]
  rfl

def known (u : V) : Fin 3 → V :=
  ![u 0 ^2 • u, (2*u 0*u 1) • u, u 1^2 • u]

lemma known_ray (u : V) : ray u = atom (known u) := by
  ext y
  simp [ray,atom,bval,known,smul_dotProduct, dotProduct_comm u y.2]
  ring

theorem op_matches : Matches baseOp := by
  intro u x
  rw [known_ray, base_atom]
  unfold gpAt
  simp only [show known u 0 = u 0^2 • u from rfl, show known u 1 = (2*u 0*u 1) • u from rfl, show known u 2 = u 1^2 • u from rfl, Pi.smul_apply,
    smul_dotProduct, smul_eq_mul]
  have he : u ⬝ᵥ yy x = rp u x := by simp [yy, rp, dotProduct, Fin.sum_univ_succ]
  rw [show u 0^2 * u 0 = u 0^3 by ring,
    show 2*u 0*u 1*u 0 = 2*u 0^2*u 1 by ring,
    show 2*u 0*u 1*u 1 = 2*u 0*u 1^2 by ring,
    show u 1^2*u 0 = u 0*u 1^2 by ring, show u 1^2*u 1=u 1^3 by ring,he]
  rw [rank_eval]
  unfold respond lp rp yz; congr 1 <;> ring

end Plane
end ConvexSextic46
end
end PartInterp
