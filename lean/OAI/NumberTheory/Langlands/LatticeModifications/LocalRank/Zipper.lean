module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.PoseMerge
public import OAI.NumberTheory.Langlands.LatticeModifications.CatWords.SlotProduct
import OAI.NumberTheory.Langlands.LatticeModifications.FacetTail

/-!
# Duo identity for arrays

The convolution calculation here uses exact identities *before*
the limit. Pair the raw arrays by `Pose.zip`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open CategoryTheory.Langlands

open Filter FieldSetup Langlands.Depths Venue.Pose
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p} {i : I}
    {B D : Badges}
    (h : CatWords A B D) (dis : Disjoint A.slots B.slots)
    (s : Finset (r.poses A i)) (t : Finset (r.poses B i))

open Classical in
def zipped : Finset (r.poses D i) :=
  (s ×ˢ t).image (fun x => zip h x.1 x.2)

include h dis
lemma scale_mul : scale f r D i = scale f r A i * scale f r B i := by
  unfold scale
  rw [h.reserve_unit _ _ _ _ _ dis, h.slot_sigma _ dis, mul_mul_mul_comm]

variable [VelocityKit.{0}] (rig : f.Rigorous)
include rig

private lemma merge_exists (e : f.Single) :
    ∃ k : IsoA (r.bundle e.D ⊤ A i ⊗ₒ r.bundle e.D ⊤ B i) (r.bundle e.D ⊤ D i),
      ∀ x y,
      ((gen e.C).iso k).sub
        ((r.cut e.D ⊤ A i x).tensor (r.cut e.D ⊤ B i y)) =
        r.cut e.D ⊤ D i (zip h x y) := by
  obtain ⟨q,-,eq⟩ := rig.member e.has
  rw [← eq]
  exact ⟨_,fun x y => Station.cut_merge r ⊤ q h (zip_left h x y) (zip_right h x y dis)⟩

private lemma enamel_exists (e : f.Single) {a w : ℝ} (ha : 0 ≤ a) (hw : a ≤ w) :
    ∃ k : IsoA (r.bundle e.D ⊤ A i ⊗ₒ r.bundle e.D ⊤ B i) (r.bundle e.D ⊤ D i),
      enamel k a (pack e s w a) (pack e t w a) =
        pack e (zipped h s t) w a := by
  classical
  obtain ⟨k,merge⟩ := merge_exists (r := r) (i := i) h dis rig e
  refine ⟨k, ?_⟩
  unfold pack enamel zipped
  rw [facet_finSup_genTail ha hw (fun _ _ => le_rfl) (fun _ _ => le_rfl),
    Finset.sup_image, Finset.sup_product_left]
  apply eq_of_forall_ge_iff
  intro z
  rw [Mor.push_le_iff]
  simp only [Finset.sup_le_iff, add_sub_cancel_right, Function.comp_apply]
  simp_rw [← Mor.push_le_iff, ← genTail_push k.hom_isIso.strictMono, ← merge]
  rfl

lemma cant_zip (e : f.Single) {u w a c : ℝ} (hu : 0 < u)
    (ha : 0 ≤ a) (hac : a ≤ c) (hw : u*c ≤ w) :
    (cant e s hu w c).duo (cant e t hu w c) a =
      rk (pack e (zipped h s t) w (u*a)) / (u*scale f r D i) := by
  have p := mul_nonneg hu.le ha
  have aw := (mul_le_mul_of_nonneg_left hac hu.le).trans hw
  have thru {A : Badges} (s : Finset (r.poses A i)) (x) (hx : 0 ≤ x) (xa : x ≤ a) :
      (cant e s hu w c).tune x = (cant e s hu w a).tune x := by
    rw [cant_tune e s hu hw hx (xa.trans hac), cant_tune e s hu aw hx xa]
  obtain ⟨k,eq⟩ := enamel_exists h dis s t rig e p aw
  rw [duo_eq ha (thru s) (thru t), ← eq, scale_mul h dis]
  exact Melody.reverse_duo hu _ k _ ha (p.trans aw) (pack_killed _ _ p aw)
    (pack_killed _ _ p aw)

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
