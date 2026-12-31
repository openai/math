module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Dock
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # From subobjects to triangles after realizing the coefficients -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open scoped Ac

variable {H : Heart} {m : Mint H}
variable {X Y Z U : H.C} {k : Mor X U} {a : Mor Y U} {b : Mor Z U}
variable {r : ℝ}

theorem triangle_up (h : m.Good r) {q : Mor U Y} (t : ShortExactA k q) :
    m.metal.C.triCat.tri (m.up.map k) (m.up.map q) :=
  Cuts.shortExact_iff.mp (h.exact t)


private theorem projShort (g : k.Monic) : ShortExactA k k.range.proj :=
  ⟨g, ExactA.iff_range.mpr (Sb.ker_proj _).symm, Sb.proj_epic _⟩

theorem green_up (h : m.Good r) (g : k.Monic) : Green m.metal (m.up.map k) :=
  ⟨(m.lift _).2,(m.lift _).2,_,_,triangle_up h (projShort g),(m.lift _).2⟩

theorem leads_up (m : Mint H) (ha : a.Monic) (s : k.range ≤ a.range) :
    Leads (m.up.map k) (m.up.map a) := by
  obtain ⟨_,rfl⟩ := ha.exists_lift _ s
  exact ⟨_,Functor.map_comp _ _ _⟩

theorem same_up (m : Mint H) (hk : k.Monic) (ha : a.Monic) (s : k.range = a.range) :
    Same (m.up.map k) (m.up.map a) := by
  let f := hk.iso ha s
  have e : Same (C := H.C) k a := ⟨⟨f.hom,f.inv,f.hom_inv,f.inv_hom⟩, (hk.iso_hom ha s).symm⟩
  exact e.map m.up

theorem dock_up (h : m.Good r) (hk : k.Monic) (ha : a.Monic) (hb : b.Monic)
    (s : k.range = a.range ⊓ b.range) (t : a.range ⊔ b.range = ⊤) :
    Dock (C := m.metal.C.triCat) (m.up.map k) (m.up.map a) (m.up.map b) := by
  obtain ⟨f,rfl⟩ := ha.exists_lift _ (s ▸ inf_le_left)
  refine ⟨_,Functor.map_comp _ _ _,_,_,triangle_up h (projShort hb),?_⟩

  rw [← Functor.map_comp]
  refine triangle_up h (q := a ≫ₐ _) ⟨hk.of_seq,ExactA.iff_range.mpr ?_,Mor.epic_iff_range.mpr ?_⟩
  · apply ha.push_injective
    rw [← Mor.range_seq,s,Mor.ker_seq,Sb.ker_proj,Mor.push_pull,inf_comm]
  · rw [Mor.range_seq]
    apply (Sb.proj_epic _).pull_injective
    rw [Mor.pull_top,Mor.pull_push,Sb.ker_proj,t]

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
