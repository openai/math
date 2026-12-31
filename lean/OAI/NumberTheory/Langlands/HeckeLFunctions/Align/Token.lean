module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Trade

/-!
# Order tokens
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align
@[expose] public section
open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {ι : Type} {X Y : L.Spool}

def tensorOp (x : Op ι X) (y : Op ι Y) : Op ι (X.tensor Y) :=
  onOp (X.wr Y) x * onOp (X.wl Y) y

lemma tensorOp_hom (x : Op ι X) (y : Op ι Y) (i) :
    KEnd.hom (tensorOp x y i) = KEnd.hom (x i) ⊗ₐ KEnd.hom (y i) :=
  KEnd.hom_left_mul_right ..

def tensorUnit (x : (Op ι X)ˣ) (y : (Op ι Y)ˣ) : (Op ι (X.tensor Y))ˣ :=
  Units.map (onOp (X.wr Y)).toMonoidHom x * Units.map (onOp (X.wl Y)).toMonoidHom y

lemma tensorUnit_val (x : (Op ι X)ˣ) (y : (Op ι Y)ˣ) :
    (tensorUnit x y).val = tensorOp x.val y.val := rfl

lemma commute_pad (x : Op ι X) (y : Op ι Y) :
    Commute (onOp (X.wr Y) x) (onOp (X.wl Y) y) := funext fun _ => KEnd.commute ..

lemma tensorUnit_inv (x : (Op ι X)ˣ) (y : (Op ι Y)ˣ) :
    (tensorUnit x y)⁻¹ = tensorUnit x⁻¹ y⁻¹ := by
  rw [tensorUnit,tensorUnit,mul_inv_rev,map_inv,map_inv]
  exact Units.ext (commute_pad (x⁻¹).val (y⁻¹).val).eq.symm

namespace Market

variable {R P : Type} [Ring R] [Algebra B.k R]
variable {m : Market L ι R P} {u : (Op ι Y)ˣ} {p : P}

/-- Unit to clear against: its **inverse** has certified lower bound. -/
structure Token (m : Market L ι R P) (u : (Op ι Y)ˣ) (p : P) : Prop where
  pos : Y.Pos
  voucher : m.Voucher ∅ u p

lemma token (hy : Y.Pos) {x : Op ι Y} (hx : x ∈ m.cash Y)
    (hc : Commute x u.val)
    (h : ∀ f ∈ m.placed Y, onOp f x ∈ m.shown → m.sale (onOp f (u⁻¹).val) p) :
    m.Token u p where
  pos := hy
  voucher := by
    refine ⟨{x}, Set.singleton_subset_iff.mpr hx, ?_, ?_, by simp,
      fun f hf hI => h f hf (hI (Set.mem_singleton x))⟩
    · rintro _ rfl _ rfl; exact Commute.refl _
    · rintro _ rfl; exact hc

variable [AddCommMonoid P] [LE P] (hm : m.Valid)
include hm

lemma Token.pad (h : m.Token u p) (hx : X.Pos) :
    m.Voucher (Set.range (onOp (X.wr Y))) (Units.map (onOp (X.wl Y)).toMonoidHom u) p := by
  obtain ⟨I,hI,c,e,-,a⟩ := h.voucher
  refine ⟨onOp (X.wl Y) '' I, Set.image_subset_iff.mpr (fun _ hi =>
    hm.cashWl _ _ (hI hi)), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩; exact (c _ hi _ hj).map _

  · rintro _ ⟨i,hi,rfl⟩; exact (e _ hi).map (onOp (X.wl Y))
  · rintro _ ⟨x,rfl⟩
    refine ⟨?_, commute_pad x _⟩
    rintro _ ⟨i,-,rfl⟩; exact commute_pad x i
  · intro f hf hg
    exact a _ (hm.placedWl hx hf) (fun _ hi => hg ⟨_,hi,rfl⟩)

lemma Token.trade (h : m.Token u p) (hx : X.Pos) {x : Op ι X}
    (he : tensorOp x u.val ∈ m.cash _) : m.Trade x p :=
  ⟨_,_,_,Later.wr1 X h.pos,h.pad hm hx,he⟩

lemma Token.tensor {v : (Op ι X)ˣ} {q} (g : m.Token v q) (h : m.Token u p) :
    m.Token (tensorUnit v u) (q+p) where
  pos := g.pos.tensor h.pos
  voucher := by
    have k := g.voucher.join hm (Later.wr1 X h.pos) (h.pad hm g.pos)
    rw [Set.image_empty] at k
    exact k

lemma Token.mono (h : m.Token u p) {q} (hq : q ≤ p) : m.Token u q :=
  let ⟨hx,I,a,b,c,d,e⟩ := h
  ⟨hx,I,a,b,c,d,fun f hf g => hm.mono (e f hf g) hq⟩

end Market
end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
