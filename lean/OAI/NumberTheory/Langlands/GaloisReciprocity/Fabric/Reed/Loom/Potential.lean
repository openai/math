module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Rent

/-!
# Cross-slot potential estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (x : L.Cut X i) (z : L.Cut Y i)
  (hs : Y.side = X.side.flip) (w : NNReal)
  (hw : X.otherMass < w) (hy : Y.mass < w)

private abbrev duality :=
  X.mass * Y.mass * ((L.reduce Y).flag (L.fire x)).pair (Score2.ind z)

include hs hw hy

private theorem quota_potential (hx : 0 < X.mass) :
    ↑(L.quota x w + - L.duality x z : ℝ) ≤
      L.tax X (L.drape x w ⊓ L.dye X.side.flip z w) := by
  have h : (tag X.side.flip X).mass ≤ w := by rw [mass_tag]; exact hw.le
  have k : (tag X.side.flip Y).mass ≤ w := by rw [mass_tag,← hs]; exact hy.le
  unfold duality
  rw [mul_comm X.mass,mul_assoc]
  refine L.rent x w inf_le_left (((L.tick_spatter x hx z).const_mul Y.mass).neg) ?_
  intro t
  have g := wing_charge (L.fits _ x) (L.fits _ z) h k
    (L.sail_cover x w (X.otherMass_nonneg.trans_lt hw) t)
  have e := L.back_cost z ((L.flash x).ge t)
  rw [hs] at e
  rw [mass_spark,answer,e] at g
  exact g

private theorem tax_potential (hx : X.Active) {ε : ℝ} (he : L.base.fuel x ≤ ε) :
    L.tax X (L.drape x w) ≤
      L.tax X (L.drape x w ⊓ L.dye X.side.flip z w) + ↑(L.duality x z + ε : ℝ) := by
  calc L.tax X (L.drape x w) ≤ ↑(ε + L.quota x w : ℝ) := L.tax_le x w hx.reg hw he
       _ ≤ _ := by
        refine le_trans ?_ (add_le_add (L.quota_potential x z hs w hw hy hx.pos) le_rfl)
        rw [← EReal.coe_add]
        exact le_of_eq (by congr 1; ring)

omit hw hy in
theorem potential (hx : X.Active) {ε : ℝ} (he : L.base.fuel x ≤ ε)
    (hw : X.otherMass < w) (hy : Y.mass < w) :
    let u := (L.deck Y.side).read x w
    let v := (L.deck Y.side).read z w
    (c.seat A).ht (b.r.tile i) w u ≤ (c.seat A).ht (b.r.tile i) w (u ⊔ v) +
      ↑(X.mass * Y.mass * ((L.reduce Y).flag (L.fire x)).pair (Score2.ind z) + ε : ℝ) := by
  rw [hs]
  have u := L.read_drape x w hw
  have k : X.side.flip.mass Y.thick < w := by rw [←hs]; exact hy
  have h := u.height
  have g := (u.inf (L.read_dye _ z k)).height
  rw [swap_x] at h g
  exact le_trans h.le ((L.tax_potential x z hs w hw hy hx he).trans (add_le_add g.ge le_rfl))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
