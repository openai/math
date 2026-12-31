module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Stripe
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CheckoutSample
public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Visibility comparison by vertical sampling above a Move
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Stripe

open CategoryTheory Lab DG Venue _root_.Filter

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ}
variable {a b : Stripe L M} {p : Route ι κ} {c : Seal.Mode} {r : ℝ} {U : UFrame I}
    {S : I → Scene L} {W : I → Venue M}
    {g : ∀ i, (S i).seed.Rep (W i).C.Obj}

variable [Price.InitialAPI] [BookLaw] [SealLaw]

theorem sweep {h j} {V : (a.box c).C ⟶ a.v.C}
    {f : (b.box c).C ⟶ (mix U (fun i => (S i).sec c)).C}
    {F : b.v.C ⟶ (mix U W).C}
    (m : a.Move b c p r r h j)
    (pt : a.scene.Points c a.v p a.cast 1 V)
    (batch : Batch U S c W p g)
    (small : (b.box c).Passport (mix U (fun i => (S i).sec c)) (.id _) 1 f)
    (large : b.v.Passport (mix U W) (.id _) 1 F)
    (check : b.scene.CheckAcrossSample c b.cast U S c W g f F)
    {y} (pay : Purse U W (p L.base) y)
    {z} (row : ∀ᶠ i in U.f, (S i).Tender c (W i) p (g i) (y i) (z i)) :
    V.pull ((j ≫ F).pull (pool U W y)) = (h ≫ f).pull (pool U (fun i => (S i).sec c) z) := by
  have hy := pay.pool batch.target m.tgt.base
  have hz := ((batch.purse pay row).pool batch.source (L.tube_subset_ctube L.base_mem)).isCharge
  have fy := hy.collect_quotes (large.quotes m.tgt.base)
  have jy := fy.collect_quotes (m.out_pass.quotes m.src.base)
  have root : a.rebate c p _ = _ :=
    (pt.tender m.src.staffed m.src.license jy).tender_eq m.src.source m.src.license jy
  have turn : f.collect 1 (pool U _ z) = b.rebate c p (F.collect 1 (pool U W y)) :=
    check.collect m.tgt.source m.tgt.license batch
      (fun _ v => (small.open_quotes v).shows m.tgt.staffed.bench batch.source.mix.bench v v)
      (fun _ v => large.quotes (batch.safe.maps_closed v)) pay (m.tgt.sold.tender _) row
  have e : (h ≫ f).collect r (pool U _ z) =
      (V ≫ j ≫ F).collect r (pool U W y) :=
    calc
      _ = (h ≫ f).collect (r * 1) _ := by rw [mul_one]
      _ = (V ≫ j ≫ F).collect (1 * (r * 1)) _ := by
        rw [hz.collect_comp, turn, m.rebate_eq fy, root, hy.isCharge.collect_comp,
          hy.isCharge.collect_comp]
      _ = _ := by rw [mul_one, one_mul]
  rw [← hy.isCharge.pull_comp]
  exact Eq.trans ((DMap.collect_eq_iff _ _ _ m.in_pass.pos.ne').mp e.symm)
    ((DMap.collect_eq_iff _ _ _ m.in_pass.pos.ne').mp rfl).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Stripe
