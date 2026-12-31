module

public import OAI.NumberTheory.Langlands.CocycleBalance
public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.TimeGroup

/-!
# Resolutions

Over an abstract system with a flow, take an enlarged system with an
action of time × a compact Lie group; invariants under the compact group
recover the original system; and there is a regular label for the compact
group. Resolution produces the continuous system of connectors we need:
take mixed edges between different translates of the regular label. This
circumvents working with the group of connectors, since we solve lifting
to the syntactic root directly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

open Multiplicative
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C}

structure Resolution (a : S.RightAct (Multiplicative ℝ)) (f : S.Emb T) (X : C)
    (G : Type) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] where
  d : T.RightAct (TimeGroup G)
  cont : d.IsContinuous
  over (z) : (d.act z).comp f = f.comp (a.act z.1)
  invariants {Y : C} (x : T.pred Y) (h : ∀ g, d.act (1,g) x = x) : f.range.mem x
  u : T.Label X G
  pos : 0 < T.mass X
  law : u.law = haarProb G
  regular (g) : (d.act (1,g)).label u = u.shift g⁻¹

namespace Resolution

variable {a : S.RightAct (Multiplicative ℝ)} {f : S.Emb T} {X : C}
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    (R : Resolution a f X G)

theorem fix (g : G) : (R.d.act (1,g)).comp f = f := by simp [R.over]

include R in
theorem pos_base : 0 < S.mass X := by rw [f.mass_eq]; exact R.pos

def slot (t : ℝ) : T.Label X G := (R.d.act (ofAdd t,1)).label R.u

@[simp] theorem slot_zero : R.slot 0 = R.u := by
  rw [slot, show (ofAdd 0,1) = (1 : TimeGroup G) from rfl, R.d.act_one, Emb.id_label]

theorem law_slot (t) : (R.slot t).law = haarProb G := by simp [slot, R.law]

theorem act_slot (t) (z : TimeGroup G) :
    (R.d.act z).label (R.slot t) = (R.slot (t+z.1.toAdd)).shift z.2⁻¹ := by
  rw [slot, ← Emb.comp_label, ← R.d.act_mul,
    show (ofAdd t,1) * z = (1,z.2) * (ofAdd (t+z.1.toAdd),1) by ext <;> simp,
    R.d.act_mul, Emb.comp_label, R.regular]
  exact Meter.push_shift ..

theorem deck_slot (t) (g : G) :
    (R.d.act (1,g)).label (R.slot t) = (R.slot t).shift g⁻¹ := by
  rw [R.act_slot]
  simp

attribute [local instance 90] polishSpace_of_lc
variable [T.Independent] [T.Complete]

theorem exists_edge (t s) : ∃ p, f.label p = (R.slot t).cross (R.slot s) := by
  rw [← Emb.hasLabel_range]
  exact fun D ↦ R.invariants _ fun g ↦ congrArg (·.cell D) (show
    (R.d.act (1,g)).label ((R.slot t).cross (R.slot s)) = _ by
      rw [Emb.label_cross, R.deck_slot, R.deck_slot, Meter.cross_shift])

def edge (t s : ℝ) : S.Label (X ⊗ₒ X) G := (R.exists_edge t s).choose

theorem label_edge (t s) : f.label (R.edge t s) = (R.slot t).cross (R.slot s) :=
  (R.exists_edge t s).choose_spec

theorem law_edge (t s) : (R.edge t s).law = haarProb G := by
  rw [← f.law_label, R.label_edge, Meter.law_cross, R.law_slot, R.law_slot]
  exact haarProb_prod_map _ measurable_inv

theorem act_edge (t s r) :
    (a.act (ofAdd r)).label (R.edge t s) = R.edge (t+r) (s+r) := by
  apply f.label_injective
  have h := R.over (ofAdd r,1)
  dsimp only at h
  rw [← Emb.comp_label, ← h, Emb.comp_label, R.label_edge, Emb.label_cross,
    R.act_slot, R.act_slot, Meter.cross_shift, R.label_edge]
  rfl

theorem splits_zero : T.Splits X (f.label (R.edge 0 0)) R.u := by
  rw [R.label_edge, R.slot_zero]; rfl

variable [S.Complete]

theorem triangle (t s r) : S.Triangle X X X (R.edge t s) (R.edge s r) (R.edge t r) := by
  rw [← f.label_triangle, R.label_edge, R.label_edge, R.label_edge]
  exact Meter.triangle_cross ..

theorem balanced (t) : S.Balanced X (R.edge t t) :=
  ⟨⟨R.pos_base, R.triangle ..⟩, R.law_edge ..⟩

theorem connects (t s) : S.Connects X X (R.edge t t) (R.edge s s) (R.edge t s) :=
  ⟨R.triangle .., R.triangle ..⟩

end Resolution
end OAI.NumberTheory.Langlands.WireSys
