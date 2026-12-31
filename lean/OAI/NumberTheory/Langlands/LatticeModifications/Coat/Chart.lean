module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatDefs
public import OAI.NumberTheory.Langlands.Sq.Sq

/-!
# Ambient subquotient charts of carrying arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]

namespace Coat

variable {R : Graded N G} {F : AF N C} {a : Active F} {g h k : G} {X Y : N}

variable [Abel C]

def cospan {B V A : C} (p : Mor B A) (i : Mor V A) (hp : p.Epic) (hi : i.Monic) :
    Sq B V where
  rel := (bip.lift bip.snd (bip.fst ≫ₐ p)).pull i.graph

  single := by
    intro x y y'
    simp only [Mor.mem_pull, Mor.mem_graph, bip.lift_apply, Mor.seq_apply,
      bip.fst_pair, bip.snd_pair]
    intro h h'
    exact hi (h.trans h'.symm)
  onto y := by
    obtain ⟨x,h⟩ := hp (i y)
    refine ⟨x, ?_⟩
    simpa using h.symm

theorem cospan_has {B V A : C} {p : Mor B A} {i : Mor V A} {hp hi} {x y} :
    (cospan p i hp hi).has x y ↔ i y = p x := by
  simp [cospan, Sq.has]

variable (c : Coat R)

theorem i_monic (F : AF N C) (X g) : (F.map (X ◁ₐ c.i.app g)).Monic := by
  intro x y h
  have h := congrArg (F.map (X ◁ₐ c.ρ g)) h
  simpa only [← Mor.seq_apply, ← AF.map_seq, ← wl_seq, c.iρ, tMap_aid,
    AF.map_aid, Mor.aid_apply] using h

theorem π_epic (F : AF N C) (X g) : (F.map (X ◁ₐ c.π.app g)).Epic := by
  intro x
  refine ⟨(F.map (X ◁ₐ c.σ g)) x, ?_⟩
  rw [← Mor.seq_apply, ← AF.map_seq, ← wl_seq, c.σπ, tMap_aid, AF.map_aid, Mor.aid_apply]

def chart (F : AF N C) (X g) : Sq (F (X ⊗ₒ c.B.v g)) (F (X ⊗ₒ R.v g)) :=
  cospan _ _ (c.π_epic F X g) (c.i_monic F X g)

variable {c}

theorem chart_has {x y} :
    (c.chart F X g).has x y ↔ (F.map (X ◁ₐ c.i.app g)) y = (F.map (X ◁ₐ c.π.app g)) x :=
  cospan_has

theorem rep_iff {f : Car R a h X Y} {u : Car c.B a h X Y} :
    c.Rep f u ↔ ∀ x, (c.chart F Y h).has (u.arr x) (f.arr x) := by
  simp only [chart_has, ← Mor.seq_apply, Rep, ← Car.arr_push]
  exact ⟨fun H _ => by rw [H], fun H => Car.ext (Mor.ext H)⟩

theorem Rep.act {f : Car R a h X Y} {u : Car c.B a h X Y}
    (hu : c.Rep f u) (e : g + h = k) {x y} (hx : (c.chart F X g).has x y) :
    (c.chart F Y k).has (u.act e x) (f.act e y) := by
  rw [chart_has, ← Mor.seq_apply, ← Mor.seq_apply, Car.push_act, Car.push_act,
    Mor.seq_apply, Mor.seq_apply, chart_has.mp hx, hu]

/-- Candidate sending an ambient column to the subquotient, compatible with
representation when the column lies in the upper part of the chart. -/
def descend (u : Car c.B a g X Y) : Car R a g X Y :=
  Car.mk (u.arr ≫ₐ F.map (Y ◁ₐ (c.π.app g ≫ₐ c.ρ g)))

theorem descend_eq {u : Car c.B a g X Y} {x y}
    (hx : (c.chart F Y g).has (u.arr x) y) :
    (descend u).arr x = y := by
  rw [descend, Car.arr_mk, wl_seq, AF.map_seq, Mor.seq_apply, Mor.seq_apply,
    ← chart_has.mp hx, ← Mor.seq_apply, ← AF.map_seq, ← wl_seq, c.iρ,
    tMap_aid, AF.map_aid, Mor.aid_apply]

theorem rep_descend {u : Car c.B a g X Y}
    (hu : ∀ x, u.arr x ∈ (c.chart F Y g).hi) :
    c.Rep (descend u) u := by
  rw [rep_iff]
  intro x
  obtain ⟨y,h⟩ := (c.chart _ _ _).mem_hi.mp (hu x)
  rwa [descend_eq h]

end Coat

end OAI.NumberTheory.Langlands.LatticeModifications
