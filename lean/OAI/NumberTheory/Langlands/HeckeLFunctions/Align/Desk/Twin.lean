module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Step
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Transfer
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Goal

/-!
# Twin lattice transfer
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
open ArithmeticIntersections Arith FundamentalCurve Pairing
open scoped Ac
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
variable {D : Desk L ι J K b P} {X Y : L.Spool} {ℓ : L.H.TorsionLength}
open ED Forms
variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable {d : Type} [Fintype d] {m : Marking K b}
variable [AddCommMonoid P] [LE P]

/-- `t` frozen family, `u` moving family. Two steps: at width W align frozen
to moving; at width zero align moving to frozen. -/
public lemma twin (hd : D.Ready) {s} (τ : ℓ.Tariff) (wv : Weaving D.back s)
    (tf : D.Transfers m s ℓ) {t u : Tube ι d X} {a z z' δ ε}
    (ht : t.Works D.back s) (hu : u.Works D.back s)
    (gt : D.Goal m t a z δ) (gu : D.Goal m u a z' ε)
    {W : Width d} (ha : shapeWidth a = W)
    (n₁ : D.Near ℓ X (D.lats t 0)) (n₂ : D.Near ℓ X (D.lats t W))
    (n₃ : D.Near ℓ X (D.lats u 0))
    {p q r p' q' r' p'' q'' η}
    (h : D.Step ℓ X (D.lats t W) (D.lats u W) p q r)
    (k : D.Step ℓ X (D.lats u 0) (D.lats t 0) p' q' r')
    (hp : p'' ≤ p+p') (hq : q'' ≤ q+q') (he : (ε+δ)+(ε+δ) < η) :
    D.Ticket m ℓ (z' - z) p'' q'' (ε+δ) (r+r'+η) := by
  obtain ⟨Y,v,_,_,w,hv⟩ := wv.weave ht hu
  let I : J → Arith.Form Y.gen := fun _ => Y.h.form
  have e (S T : Width d) : D.lats v (S.sum T) =
      fun j => (D.lats t S j).tensor ((D.lats u T j).tensor (I j)) :=
    funext fun _ => w.lat _ _ _
  have st : D.Step ℓ _ (D.lats v (W.sum 0)) (D.lats v ((0 : Width d).sum W)) p'' q'' (r+r') := by
    rw [e, e]
    have b₁ := h.wr τ (ht.pos.tensor w.pos) (fun j => (D.lats u 0 j).tensor (I j))
    have b₂ := (k.wr τ w.pos I).wl τ ht.pos (D.lats u W)
    have b₃ := Step.swap hd τ (D.lats u W) (D.lats t 0) I
    have b := (b₁.trans hd τ b₂).trans hd τ b₃
    rw [add_zero, add_zero, add_zero] at b
    exact b.mono hd hp hq
  obtain ⟨_,mv⟩ := st
  refine tf hv (gt.diff gu hd.market ht.pos hu.pos w) ?_ ?_ ?_ mv _ he
  · rw [← Width.sum_zero_zero, e]
    exact n₁.tensor τ (n₃.tensor τ (.base D τ Y))
  · rw [e]
    exact n₂.tensor τ (n₃.tensor τ (.base D τ Y))
  · rw [shapeWidth_diff, ha, ← Width.sum_sub, zero_sub, sub_zero]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
