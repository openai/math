module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Pen
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Scores
public import OAI.NumberTheory.Langlands.Tensor.Subbox

/-!
# Redeeming bonus coupons

When bonus taps are installed we may replace ordinary coupons with
scored ones: a reallocation of powers locally at each distinguished
lane. This is a subbox operation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Tensor

variable {E K A B C : Type}

/-- Obtain by taking subbox and lowering scores. -/
inductive SlotBox : Sheet E A → Sheet E A → Prop where
  | mk {α β} [Countable α] [Countable β] {s : SFormat E α} {t : SFormat E β} {v w}
    (f : α → β) (h : s.fmt.Subbox t.fmt f) (e : ∀ i, w (f i) = v i)
    (hs : ∀ i, s.score i ≤ t.score (f i)) :
    SlotBox (.mk s v) (.mk t w)

namespace SlotBox
variable {u u' : Sheet E A}

lemma refl (u : Sheet E A) : SlotBox u u := by
  induction u using Sheet.inductionOn
  exact .mk _ (.id _) (fun _ => rfl) (fun _ => le_rfl)

lemma zipWith (h : SlotBox u u') {v v' : Sheet E B} (k : SlotBox v v') (f : A → B → C) :
    SlotBox (u.zipWith v f) (u'.zipWith v' f) := by
  obtain ⟨_,h,e,s⟩ := h
  obtain ⟨_,k,d,t⟩ := k
  rw [Sheet.zipWith_mk,Sheet.zipWith_mk]
  exact .mk _ (h.prod k) (fun _ => congrArg₂ f (e _) (d _))
    (fun _ => add_le_add (s _) (t _))

lemma mul [Mul A] (h : SlotBox u u') {v v'} (k : SlotBox v v') : SlotBox (u*v) (u'*v') :=
  h.zipWith k _

lemma prod [CommMonoid A] {I} (s : Finset I) {x y : I → Sheet E A}
    (h : ∀ i, SlotBox (x i) (y i)) :
    SlotBox (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl _
  | insert a _ ha ih => rw [Finset.prod_insert ha,Finset.prod_insert ha]; exact (h a).mul ih

lemma cost_le [Field K] {x y : Sheet E K} (h : SlotBox x y)
    {p : Price E K} {τ : Tariff K} (hp : p.SheetLaw τ) :
    p.cost x ≤ p.cost y := by
  obtain ⟨f,h,e,s⟩ := h
  rw [hp.cost_mk,hp.cost_mk,← funext e]
  apply le_trans _ (hp.box_le _ _ ⟨f,h.injective⟩ h.box)
  rw [← add_zero (p.total _ (_ ∘ _)), ← EReal.coe_zero]
  exact hp.mono (Format.ext fun _ _ _ => (h.fmt ..).symm) _ _
    (fun i _ => (s i).trans_eq (add_zero _).symm)

lemma apply_le [Field K] [CommRing A] [Algebra K A] (h : SlotBox u u')
    {p : Price E K} {τ : Tariff K} (hp : p.SheetLaw τ) (w : Back E K A) :
    p.cost (w.applyTo u) ≤ p.cost (w.applyTo u') :=
  ((refl w).zipWith h _).cost_le hp

end SlotBox

namespace Stencil

variable {J : Job} (P : Stencil J)

variable {P}

namespace Rig

variable (g : Rig P)
variable (b : ℝ)

def site (s) (i : g.Leg s) := (g.coupon s i).1

def fee (s) (i : g.Leg s) := (g.coupon s i).2 / b

def basic (s i) (k : ℕ) := g.fee b s i * k

def rootFee := -g.root / b

def rootScore (k : ℕ) := g.rootFee b * k

def paidL (i k) := g.basic b J.left i k + g.scoreL b i k
def paidR (i k) := g.basic b J.right i k + g.scoreR b i k

variable [CommRing A]

def book (s) (z : A) :=
  Pen.legs (g.site s) (g.basic b s) z

lemma book_eq (s) (z : A) : g.book b s z = ∏ i, tap b (g.coupon s i) z := by
  have e (i) : g.basic b s i = fun k : ℕ => k * ((g.coupon s i).2 / b) := funext fun _ => mul_comm ..
  simp only [book,Pen.legs,tap,site,e]

def bookL (z : A) := Pen.legs (g.site J.left) (g.paidL b) z

def bookR (z : A) := Pen.legs (g.site J.right) (g.paidR b) z

def prize (z : A) := ∏ l, tap b (g.bonus l) z

variable {b}

private def stamp (x : Space) (w : ℕ → ℝ) (z : A) :=
  Sheet.mk (.single x w) (fun k => z ^ k)

private lemma pair_single (x : Space) {α β : Type} :
    (Format.single x).prod (Format.single x) = (Format.single x : Format Space (α × β)) := by
  ext _ _ _
  simp [Prod.ext_iff, imp_and]


private lemma lane (hb : 0 < b) (x y : A) (l) :
    SlotBox
      (stamp (g.place l) (g.paidL b (.inl l)) x *
        stamp (g.place l) (g.paidR b (.inl l)) y)
      (stamp (g.place l) (g.basic b J.left (.inl l)) x *
        stamp (g.place l) (g.basic b J.right (.inl l)) y *
        tap b (g.bonus l) (x * y^J.m)) := by
  let d (k : ℕ × ℕ) := min k.1 (k.2 / J.m)
  let f (k : ℕ × ℕ) := ((k.1 - d k, k.2 - J.m*d k), d k)
  have L (k) : (f k).1.1 + (f k).2 = k.1 := Nat.sub_add_cancel (min_le_left ..)
  have R (k) : (f k).1.2 + J.m * (f k).2 = k.2 :=
    Nat.sub_add_cancel ((Nat.mul_le_mul_left _ (min_le_right ..)).trans (Nat.mul_div_le ..))
  simp only [stamp,tap,Sheet.mk_mul]
  refine .mk f ?_ (fun k => ?_) (fun k => ?_)
  · have e : (g.bonus l).1 = g.place l := rfl
    simp only [e,SFormat.prod_fmt,SFormat.single_fmt,pair_single]
    exact .single _ (Function.LeftInverse.injective (g :=
      fun j => (j.1.1 + j.2,j.1.2 + J.m*j.2)) (fun k => Prod.ext (L k) (R k)))
  · rw [mul_pow,mul_mul_mul_comm,← pow_add,L,← pow_mul,← pow_add,R]
  · simp only [SFormat.prod_score,SFormat.single_score,paidL,paidR]
    rw [add_add_add_comm]

    have h : _ ≤ g.reward b l * (f k).2 := g.score_le hb l k.1 k.2
    apply (add_le_add le_rfl h).trans_eq
    rw [← L k,← R k]
    simp only [basic,fee,coupon, Sum.elim_inl, bonus_fee, reward,Nat.cast_add,Nat.cast_mul]
    ring

private lemma regroup (L EL R ER P : Sheet Space A) :
    L * EL * (R * ER) * P = (L * R * P) * (EL * ER) := by ac_rfl

lemma redeem (hb : 0 < b) (x y : A) :
    SlotBox (g.bookL b x * g.bookR b y)
      (g.book b J.left x * g.book b J.right y * g.prize b (x*y^J.m)) := by
  simp only [bookL,bookR,book,prize,Pen.legs,Fintype.prod_sum_type]
  rw [regroup,mul_mul_mul_comm]
  apply SlotBox.mul
  · rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact .prod _ (g.lane hb x y)
  · have L (i) : g.paidL b (.inr i) = g.basic b J.left (.inr i) := funext fun _ => add_zero _
    have R (i) : g.paidR b (.inr i) = g.basic b J.right (.inr i) := funext fun _ => add_zero _
    simp only [L,R]
    exact .refl _

end Rig
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
