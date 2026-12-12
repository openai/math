module

public import OAI.Yamabe.TorusCap.Chambers.LabelFacts
public import OAI.Yamabe.TorusCap.SlopeLabels
public import OAI.Yamabe.TorusCap.Chambers.Chamber

/-! # Geometry and non-resonance of labels, both slopes -/

namespace OAI

public section
namespace Yamabe.TorusCap.Slope
open Yamabe.Monopole Yamabe.TorusCap.Chambers

theorem labels_subset_alcove (p : Slope) : p.labels ⊆ alcove := by
  intro t ht
  cases p with
  | old => exact (labels₂_subset ht).1
  | new => exact ht.1.1

theorem finite_labels (p : Slope) : p.labels.Finite := by
  cases p with
  | old => exact finite_grid.subset labels₂_subset
  | new => exact finite_labelsNew _

theorem labels_nonempty (p : Slope) : p.labels.Nonempty := by
  cases p with
  | old => exact ⟨_, active₂_mem⟩
  | new => exact ⟨_, activeNew_mem _⟩

theorem res_labels {p : Slope} {t : TorusAngles} (ht : t ∈ p.labels) : t.res = ∅ := by
  cases p with
  | old => exact res_labels₂ ht
  | new => exact res_labelsNew ht

end Yamabe.TorusCap.Slope

end

end OAI
