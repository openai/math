module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.IsoLat
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Interval

/-! Graphs of tower maps. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Tower.Hom

variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable (f : T ⟶ₜ S)

def shear : T ×ₜ S ≅ₜ T ×ₜ S :=
  ⟨(T.fst S).prod (T.snd S + f.comp (T.fst S)),
    (T.fst S).prod (T.snd S - f.comp (T.fst S)),
    fun _ => Prod.ext rfl (add_sub_cancel_right ..),
    fun _ => Prod.ext rfl (sub_add_cancel ..)⟩

def graph : (T ×ₜ S).Sub :=
  f.shear.sub ((⊤ : T.Sub).prod ⊥)

theorem mem_graph {z} : z ∈ f.graph ↔ f z.1 = z.2 := by
  change (True ∧ z.2 - f z.1 = 0) ↔ _
  rw [true_and,sub_eq_zero,eq_comm]

def graphIso : T ≅ₜ f.graph.sub :=
  ⟨(T.id.prod f).restrict _ (fun _ => (mem_graph _).mpr rfl),
    (T.fst S).comp f.graph.incl, fun _ => rfl,
    fun z => Subtype.ext (Prod.ext rfl ((mem_graph _).mp z.property))⟩

@[simp] theorem rank_graph : f.graph.rank = T.rank :=
  f.graphIso.rank_eq.symm

variable {f}


theorem Sends.graphIso_lat {L K} (h : f.Sends L K) :
    f.graphIso.lat L = f.graph.subLat (L.prod K) :=
  f.graphIso.lat_eq (fun _ hx => ⟨hx,h hx⟩) (fun _ hx => hx.1)

theorem idx_graph {L K L' K'} (h : f.Sends L K) (h' : f.Sends L' K') :
    f.graph.idx (L.prod K) (L'.prod K') = L.idx L' := by
  rw [← Sub.idx_subLat, ← h.graphIso_lat, ← h'.graphIso_lat, Iso.idx_lat]

end OAI.NumberTheory.ShaFiniteness.Tower.Hom
