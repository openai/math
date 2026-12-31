module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog
public import OAI.NumberTheory.Langlands.Tau

/-! Wheel depth data for looking through thick layers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter

/-- Central operators on an additive category -/
abbrev DialKey (C : Ac) := AT (AF.id C) (AF.id C)

/-- Wheel depth data. -/
structure Dial {I : Type} (g : PIT.Fog I) where
  W : ℝ
  key : ∀ i, ℝ → DialKey (g.C i)

namespace Dial

variable {I : Type} {g : PIT.Fog I} (d : Dial g)

/-- The central operators give a strict unital depth action,
with fog period operator given by depth `W`. -/
structure Strict (i : I) : Prop where
  unit (X) : (d.key i 0).app X = aid X
  add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X) :
    (d.key i (s+t)).app X = (d.key i s).app X ≫ₐ (d.key i t).app X
  key_W (X) : (d.key i d.W).app X = ((g.p i).τ).app X

/-- Validity assumed in long bridge APIs. -/
structure Valid : Prop where
  pos : 0 < d.W
  ae : ∀ᶠ i in g.U.f, d.Strict i

open scoped Classical in
/-- A genuine depth action each year (uses trivial fallback
in the absence of strictness). -/
def tick (i : I) (s : ℝ) : DialKey (g.C i) :=
  if d.Strict i then d.key i (max s 0) else ⟨fun _ => aid _, by simp⟩

variable {d} {i : I} {s : ℝ}

/-- Compatibility of genuine depth action with underlying dial data. -/
lemma Strict.tick_eq (h : d.Strict i) (hs : 0 ≤ s) : d.tick i s = d.key i s := by
  rw [tick, ite_eq_left h, max_eq_left hs]

variable (d) (i)

lemma tick_nonpos (hs : s ≤ 0) (X) : (d.tick i s).app X = aid X := by
  unfold tick
  split
  · rename_i h
    rw [max_eq_right hs, h.unit]
  · rfl

lemma tick_zero (X) : (d.tick i 0).app X = aid X :=
  d.tick_nonpos i le_rfl X

lemma tick_add {t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X) :
    (d.tick i (s+t)).app X = (d.tick i s).app X ≫ₐ (d.tick i t).app X := by
  unfold tick
  split
  · rename_i h
    rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), h.add hs ht]
  · exact (Mor.aid_seq (aid X)).symm

abbrev yearTau : Tau (g.C i) where
  tau s := (d.tick i s).app
  tau_nonpos := d.tick_nonpos i
  tau_add := d.tick_add i
  tau_nat s _ _ f := ((d.tick i s).natural f).symm

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
