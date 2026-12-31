module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Center
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RedPair
public import OAI.NumberTheory.Langlands.AG.QC.TensorHom

/-! # Signed interval bundle -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n r : ℕ} {d : Bool} {X Y : Space k}

def Ribbon (d : Bool) (r : ℕ) (H L : X ⟶ lat p k n) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (a : X A),
    Span d r (atL H a) (atL L a)

namespace Ribbon
variable {H L : X ⟶ lat p k n}

lemma base (h : Ribbon d r H L) (f : Y ⟶ X) : Ribbon d r (f ≫ H) (f ≫ L) :=
  fun _ _ a => h (f.app a)

lemma down (h : Ribbon true r H L) :
    GhostSystem.Lat.Down r (lat.family H) (lat.family L) := h

lemma rev (h : Ribbon false r H L) : Ribbon true r L H := h

variable [PerfectLocal p X] [PerfectLocal p Y]

/-- Gap, or dual gap if the interval direction is up. -/
def sheet : {d : Bool} → Ribbon d r H L → Bund X
  | true, h => h.down.bund
  | false, h => h.rev.down.bund.dual

lemma rank (h : Ribbon d r H L) : h.sheet.obj.HasRank r := by
  cases d
  · exact QC.HasRank.dual (E := h.rev.down.bund) h.rev.down.hasRank
  · exact h.down.hasRank

def baseDownIso (h : Ribbon true r H L) (f : Y ⟶ X) :
    (h.base f).sheet.obj ≅ (QC.pull f).obj h.sheet.obj :=
  (EQC.forget _).mapIso (asIso (GhostSystem.Lat.toPull _ _ h.down.le (GD.fromDiscrete _ f)))

lemma base_iso (h : Ribbon d r H L) (f : Y ⟶ X) :
    Nonempty ((h.base f).sheet.obj ≅ (QC.pull f).obj h.sheet.obj) := by
  cases d
  · exact ⟨QC.dualIso _ ((Bund.pull f).obj h.rev.sheet) (h.rev.baseDownIso f)⟩
  · exact ⟨h.baseDownIso f⟩

variable {A : CommAlgCat.{0} k} [PerfectRing A p]

abbrev write (h : Ribbon true r H L) (a : X A) :=
  show (atL H a).sub →ₛₗ[WittVector.constantCoeff (p := p) (R := A)] h.sheet.obj.obj a
  from GhostSystem.Lat.proj _ _ h.down.le _

lemma write_surj (h : Ribbon true r H L) (a : X A) : Function.Surjective (h.write a) :=
  GhostSystem.Lat.surj_proj _ _ _ _

lemma write_zero (h : Ribbon true r H L) (a : X A) (v) :
    h.write a v = 0 ↔ v.val ∈ (atL L a).sub := h.down.proj_eq_zero ..

lemma base_write (h : Ribbon true r H L) (f : Y ⟶ X) (a : Y A) (v) :
    (h.baseDownIso f).hom.app a ((h.base f).write a v) = h.write (f.app a) v :=
  GhostSystem.Lat.toPull_proj _ _ h.down.le (GD.fromDiscrete _ f) a v

end Ribbon
end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
