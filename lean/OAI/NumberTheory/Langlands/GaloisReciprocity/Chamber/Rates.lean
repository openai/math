module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.VoiceOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag

/-!
# Endpoint rate and Gaussianity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R]

namespace Bank

variable (b : Bank R ι)

lemma hiddenRate_nonneg : 0 ≤ b.hiddenRate := b.T.mass_nonneg b.Y
lemma markerRate_nonneg : 0 ≤ b.markerRate := b.T.mass_nonneg b.g.Solo

variable [Finite ι]

lemma hum_hidden (t) (s : b.Pane) :
    Hum (b.hidden t s) (t^2 * b.hiddenRate) := b.T.hum_tag (.left _ _) t

variable [DecidableEq ι]

lemma hum_axis (j t) (s : b.Pane) :
    Hum (b.axis j t s) (t^2 * b.markerRate) :=
  (b.T.hum_tag (b.g.coord j) t).run _

lemma hum_row (j r) (s : b.Pane) : Hum (b.row j r s) b.markerRate := by
  unfold row
  exact Hum.run (by simpa using b.hum_axis j 1 s) _

lemma hum_col (j q) (s : b.Pane) : Hum (b.col j q s) b.markerRate := by
  unfold col
  exact Hum.run (by simpa using b.hum_axis j (-1) s) _

end Bank

variable [Finite ι] {b : Rig U R ι} {r : ℝ}

namespace Rig.Rates

variable (h : b.Rates r)
include h

lemma gauss_hidden (t) : b.Gauss (b.hidden t) (t^2 * r) :=
  gauss_of (h.hidden.const_mul _) (fun i => mul_nonneg (sq_nonneg _) (b i).hiddenRate_nonneg)
    (fun i s => (b i).hum_hidden t s)

lemma nonneg : 0 ≤ r := by simpa using (h.gauss_hidden 1).nonneg

variable [DecidableEq ι]

lemma gauss_axis (j t) : b.Gauss (b.axis j t) (t^2) := by
  rw [← mul_one (t^2)]
  exact gauss_of (h.marker.const_mul _)
    (fun i => mul_nonneg (sq_nonneg _) (b i).markerRate_nonneg)
    (fun i s => (b i).hum_axis j t s)

lemma gauss_row (j u) : b.Gauss (b.row j u) 1 :=
  gauss_of h.marker (fun i => (b i).markerRate_nonneg)
    (fun i s => (b i).hum_row j (u i) s)

lemma gauss_col (j q) : b.Gauss (b.col j q) 1 :=
  gauss_of h.marker (fun i => (b i).markerRate_nonneg)
    (fun i s => (b i).hum_col j (q i) s)

end Rig.Rates

namespace Voice

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (V : Voice b L)

lemma ok_hidden (t) : V.ok (b.hidden t) := V.ok_const (fun _ _ _ => rfl)

lemma sings_hidden (h : b.Rates r) (t) : V.Sings (b.hidden t) (t^2 * r) :=
  ⟨V.ok_hidden t, h.gauss_hidden t⟩

variable [DecidableEq ι]

lemma ok_axis (j t) : V.ok (b.axis j t) := V.ok_const (fun _ _ _ => rfl)

lemma sings_axis (h : b.Rates r) (j t) : V.Sings (b.axis j t) (t^2) :=
  ⟨V.ok_axis j t, h.gauss_axis j t⟩

end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
