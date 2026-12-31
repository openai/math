module

public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.Profile.Splits

/-! A splitting profile domain is dense in mass. -/

public section

namespace OAI.NumberTheory.Langlands.Profile
open Filter
open scoped NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

theorem Splits.mass_between {D : Profile G → Prop} (h : Splits D)
    {a b} (ha : D a) (hb : D b) (hab : a ≤ b)
    {x y} (ha' : a.mass < y) (hb' : x < b.mass) (xy : x < y) :
    ∃ c, D c ∧ a ≤ c ∧ c ≤ b ∧ x < c.mass ∧ c.mass < y := by
  by_contra h'
  have down c (hc : D c) (ac : a ≤ c) (cb : c ≤ b) (hy : c.mass < y) : c.mass ≤ x :=
    le_of_not_gt fun lt => h' ⟨c,hc,ac,cb,lt,hy⟩
  refine hb'.not_ge <| h.step ha hb hab (fun c => c.mass ≤ x)
    (down _ ha le_rfl hab ha') fun z _ => ?_
  obtain ⟨p,-,-,hp,-⟩ := h z _ univ_mem 1 one_pos
  have den : 0 < p.mass + 1 := add_pos_of_nonneg_of_pos p.mass_nonneg one_pos
  obtain ⟨δ,hδ,δlt⟩ := exists_between (div_pos (sub_pos.mpr xy) den)
  let r : ℝ≥0 := ⟨δ,hδ.le⟩
  let q := r • p
  refine ⟨{z | p z = 1},hp,δ,hδ,fun c d _ hd ac cd db supp thin hc =>
    down _ hd (ac.trans cd) db ?_⟩
  have le : d - c ≤ q := by
    intro z
    by_cases e : (d - c) z = 0
    · exact e.trans_le (q.nonneg_apply z)
    · have eq : p z = 1 := supp e
      change (d - c) z ≤ δ * p z
      rw [eq, mul_one]
      exact thin z
  have bill := mass_le_mass le
  rw [mass_sub_of_le cd, mass_smul] at bill
  change _ ≤ δ * p.mass at bill
  linarith only [hc,bill,(lt_div_iff₀ den).mp δlt,hδ]
