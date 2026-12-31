module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Token

/-!
# A bid accepts clearance on the right
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Market

open FundamentalCurve Tower Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {J : Type} {X Y : L.Spool}
variable {R P : Type} [Ring R] [Algebra B.k R] {m : Market L J R P}

@[expose] public section

/-- A bid worth p, represented by a right multiplier. -/
def Bid (m : Market L J R P) (y : Op J Y) (p : P) : Prop :=
  ∀ ⦃X : L.Spool⦄, X.Pos → ∀ ⦃x : Op J X⦄,
    tensorOp x y ∈ m.cash (X.tensor Y) → m.Trade x p

variable {p : P}

lemma Trade.descend {x : Op J X} {f : X.End →ₐ[B.k] Y.End}
    (h : m.Trade (onOp f x) p) (hf : Later f) : m.Trade x p := by
  obtain ⟨_,g,_,hg,⟨_,a,b,c,d,r⟩,k⟩ := h
  exact ⟨_,_,_,hf.trans hg,⟨_,a,b,c,by rintro _ ⟨_,rfl⟩; exact d _ ⟨_,rfl⟩,r⟩,k⟩

variable [AddCommMonoid P] [LE P] (hm : m.Valid)
include hm

lemma Token.bid {u : (Op J Y)ˣ} (h : m.Token u p) : m.Bid u.val p :=
  fun _ hx _ => Token.trade hm h hx

lemma Lower.bid (hy : Y.Pos) {y z : Op J Y} (h : m.Lower z p) (e : y*z = 1) :
    m.Bid y p := by
  intro X hx x c
  have := Trade.mul hm (hm.trade_cash c) (h.later (Later.wl1 Y hx))
  rw [tensorOp, mul_assoc, ← map_mul,e,map_one,mul_one,zero_add] at this
  exact this.descend (Later.wr1 X hy)

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Market
