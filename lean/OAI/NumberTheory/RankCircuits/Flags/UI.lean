module

public import OAI.NumberTheory.RankCircuits.Flags.Hinge
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Arena.Pt
open Growth NSA

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable {X Y U W : V.Pt}

def UITail (X Y : V.Pt) : Prop :=
  ∀ ⦃a : g.R⦄, 0 ≤ a → 1 ≺ a → X.tail Y (-a) ≺ 1

structure UI (X Y : V.Pt) : Prop where
  pos : X.UITail Y
  neg : Y.UITail X

namespace UITail

lemma of_tiny (h : X.tail Y 0 ≺ 1) : X.UITail Y := by
  intro a p _
  trop [X.tail_mono Y X Y le_rfl le_rfl (neg_nonpos.mpr p)]


lemma of_shift {b : g.R} (h : X.shift b ≤ Y) (m : b ≼ 1) : X.UITail Y := by
  intro a p t
  have z := (X.tail_eq_zero Y (-a)).mpr ((shift_mono le_rfl (by trop : -a ≤ b)).trans h)
  trop

lemma of_le (h : X ≤ Y) : X.UITail Y := of_shift (b:=0) (by simpa) (by trop)
lemma refl (X : V.Pt) : X.UITail X := of_le le_rfl

lemma trans (h : X.UITail Y) (k : Y.UITail U) : X.UITail U := by
  intro a p t
  have q := X.tail_triangle Y U (-(a/2)) (-(a/2))
  rw [show -(a/2)+-(a/2) = -a by ring] at q
  trop [h (a:=a/2), k (a:=a/2)]

lemma add (h : X.UITail Y) (k : U.UITail W) : (X+U).UITail (Y+W) := by
  intro a p t
  have q := X.tail_add Y U W (-(a/2)) (-(a/2))
  rw [show -(a/2)+-(a/2) = -a by ring] at q
  trop [h (a:=a/2), k (a:=a/2)]

lemma inf (h : X.UITail Y) (k : U.UITail W) : (X ⊓ U).UITail (Y ⊓ W) := by
  intro a p t
  trop [h p t, k p t, X.tail_sort U Y W (-a)]

lemma sup (h : X.UITail Y) (k : U.UITail W) : (X ⊔ U).UITail (Y ⊔ W) := by
  intro a p t
  trop [h p t, k p t, X.tail_sort U Y W (-a)]

lemma smul (h : X.UITail Y) {c : g.R} (m : c ≼ 1) : (c • X).UITail (c • Y) := by
  rcases lt_or_ge 0 c with cp | cp
  · intro a p t
    have q := X.tail_smul Y (-(a/c)) cp.le
    rw [mul_neg, mul_div_cancel₀ _ cp.ne'] at q
    trop [h (a:=a/c)]
  · apply of_le
    flat X Y
    rw [max_eq_right cp, zero_mul, zero_mul]

lemma seg (h : X.UITail Y) (k : U.UITail W) (t : g.R) : (X.seg U t).UITail (Y.seg W t) :=
  (h.smul (by trop)).add (k.smul (by trop))

lemma cut (h : X.UITail Y) {r : g.R} (p : 0 < r) (m : 1 ≼ r) :
    ∃ a, 0 ≤ a ∧ a ≼ 1 ∧ X.tail Y (-a) ≤ r := by
  refine Legal.cut (f:=fun a => X.tail Y (-a)) (by legal) (fun _ p => h p) ?_ p m
  obtain ⟨b,pb,hb⟩ := X.exists_box
  obtain ⟨c,pc,hc⟩ := Y.exists_box
  exact ⟨b+c,add_nonneg pb pc,(hb.tail_zero hc (by trop)).le⟩

lemma of_cut (cut : ∀ r : g.R, 0 < r → 1 ≼ r →
    ∃ a, a ≼ 1 ∧ X.tail Y (-a) ≤ r) : X.UITail Y := by
  intro a p t
  by_contra! k
  obtain ⟨b,bm,bt⟩ := cut (X.tail Y (-a)/2) (by trop) (by trop)
  trop [X.tail_mono Y X Y le_rfl le_rfl (by trop : -a ≤ -b)]


lemma bdd (h : X.UITail Y) (m : V.mass ≼ 1) : X.tail Y 0 ≼ 1 := by
  obtain ⟨a,ap,am,at'⟩ := h.cut (r:=1) zero_lt_one (by trop)
  have q := X.tail_triangle Y Y (-a) a
  rw [neg_add_cancel] at q
  have s : Y.tail Y a ^ 2 = a^2 * V.mass := by
    flat Y
    rw [sub_self,zero_add,max_eq_left ap,mul_one]
  trop

lemma sq_bound {a : g.R} (p : 0 ≤ a) :
    X.tail Y 0 ^ 2 ≤ X.tail Y (-a) ^ 2 + 2*a * X.owe Y 0 := by
  flat X Y with x y
  cash

lemma tiny (h : X.UITail Y) (w : X.owe Y 0 ≺ 1) : X.tail Y 0 ≺ 1 := by
  by_contra! k
  obtain ⟨a,p,m,t⟩ := h.cut (r:=X.tail Y 0 / 2) (by trop) (by trop)
  have s := sq_bound (X:=X) (Y:=Y) p
  have u := pow_le_pow_left₀ (X.tail_nonneg Y _) t 2
  rw [div_pow] at u
  norm_num at u
  trop

end UITail


namespace UI

lemma refl (X : V.Pt) : X.UI X := ⟨.refl X, .refl X⟩
lemma symm (h : X.UI Y) : Y.UI X := ⟨h.neg, h.pos⟩
lemma trans (h : X.UI Y) (k : Y.UI U) : X.UI U := ⟨h.pos.trans k.pos, k.neg.trans h.neg⟩

lemma of_tiny (h : X.d Y ≺ 1) : X.UI Y :=
  ⟨.of_tiny (by trop [X.tail_le_d Y]), .of_tiny (by trop [Y.tail_le_d X, X.d_comm Y])⟩

lemma add (h : X.UI Y) (k : U.UI W) : (X + U).UI (Y + W) :=
  ⟨h.pos.add k.pos, h.neg.add k.neg⟩

lemma inf (h : X.UI Y) (k : U.UI W) : (X ⊓ U).UI (Y ⊓ W) :=
  ⟨h.pos.inf k.pos, h.neg.inf k.neg⟩

lemma sup (h : X.UI Y) (k : U.UI W) : (X ⊔ U).UI (Y ⊔ W) :=
  ⟨h.pos.sup k.pos, h.neg.sup k.neg⟩

lemma seg (h : X.UI Y) (k : U.UI W) (t : g.R) : (X.seg U t).UI (Y.seg W t) :=
  ⟨h.pos.seg k.pos t, h.neg.seg k.neg t⟩

lemma smul (h : X.UI Y) {c : g.R} (m : c ≼ 1) : (c • X).UI (c • Y) :=
  ⟨h.pos.smul m,h.neg.smul m⟩

lemma shift (X : V.Pt) {c : g.R} (m : c ≼ 1) : (X.shift c).UI X :=
  ⟨.of_shift (X.shift_neg_shift c).le (by trop), .of_shift le_rfl m⟩

lemma of_box {c : g.R} (h : X.box c) (m : c ≼ 1) : X.UI 0 := by
  have p : X.shift (-c) ≤ 0 := by
    flat X using h
    cash
  exact ⟨.of_shift p (by trop), .of_shift (by simpa using h.1) (by trop : -c ≼ 1)⟩

lemma bdd (h : X.UI Y) (m : V.mass ≼ 1) : X.d Y ≼ 1 := by
  have q := X.tail_sum Y 0
  rw [shift_zero, neg_zero] at q
  trop [h.pos.bdd m,h.neg.bdd m]

lemma tiny (h : X.UI Y) (w : X.d₁ Y ≺ 1) : X.d Y ≺ 1 := by
  have q := X.tail_sum Y 0
  rw [shift_zero, neg_zero] at q
  unfold d₁ at w
  trop [h.pos.tiny,h.neg.tiny]

end UI

end OAI.NumberTheory.RankCircuits.Arena.Pt
