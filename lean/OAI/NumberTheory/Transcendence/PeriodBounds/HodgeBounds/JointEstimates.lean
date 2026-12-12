module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FiniteLevel
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.StepComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Step
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits

/-!
# Listening in the salon

Convenient season API at the level of AuxiliaryCompletion instead of Dome.
Given a rehearsal at Dome level satisfying the promises with GHZ sheet,
how to check those readings using formulas in Hall / AuxiliaryCompletion.

No new estimates; wrappers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter
open scoped Alphabet _root_.Topology

lemma ThermalInput.mac_unit (F : ThermalInput) (n : ℕ) :
    uMac F.k n = F.unit n * √(Real.log F.k) := by
  unfold uMac ThermalInput.unit signal
  ring

namespace Glow.Season

variable [Digit] [OperatorBounds] [Stabilize.{1,1}] {A : Arena} {G : Glow A}
  {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (s : G.Season F (Dome F.C S)) {X : Type} [Alphabet X]

def Rings (x : G X) (a : ∀ c : G.Cast F (Dome F.C S), AuxiliaryCompletion F.C S (F.page c.n X)) : Prop :=
  ∃ b, s.Plays x b ∧ ∀ c, (b c).val = a c

lemma rings_act (x : G X) : s.Rings x (fun c => (c.act x).val) :=
  ⟨_,s.plays_act x,fun _ => rfl⟩

structure SimultaneousHodgeBounds : Prop where
  distance {X : Type} [Alphabet X] {x y : G X} {a b} :
    s.Rings x a → s.Rings y b →
    Tendsto (fun c => dist (a c) (b c) / F.unit c.n) s.L (𝓝 (dist x y))
  tile (X : Type) [Alphabet X] (u) (hu : 0 ≤ u) :
    s.Rings (G.tile X u) (fun c => AuxiliaryCompletion.put S (F.C.ghz (F.page c.n X) 0 (F.k * u)))
  zero (X : Type) [Alphabet X] :
    s.Rings (G.tile X 0) (fun c => AuxiliaryCompletion.o F.C S (F.page c.n X))
  prod {X Y : Type} [Alphabet X] [Alphabet Y] {x : G X} {y : G Y} {a b} :
    s.Rings x a → s.Rings y b →
    s.Rings (x ⊠ y) (fun c => run (F.zipG c.n X Y) (a c ⊠ b c))
  gate {X Y : Type} [Alphabet X] [Alphabet Y] {x : G X} {a} (e : X ≃ Y) :
    s.Rings x a → s.Rings (run e x) (fun c => run (F.mapG c.n e) (a c))

variable {s}

theorem FiniteCompatibility.jointEstimate
    [∀ X, WSpace (Dome F.C S X)]
    {sheet : ∀ n X [Alphabet X], ℝ → Dome F.C S (F.page n X)}
    (h : s.FiniteCompatibility sheet) (hl : FlagTests.FlagTemplateLaws F.C)
    (f : ∀ n X [Alphabet X] u, 0 ≤ u →
      (sheet n X u).val = AuxiliaryCompletion.put S (F.C.ghz (F.page n X) 0 (F.k * u))) :
    s.SimultaneousHodgeBounds where
  distance ha hb := by
    obtain ⟨_,ha,ea⟩ := ha
    obtain ⟨_,hb,eb⟩ := hb
    simp only [← ea, ← eb, CoreState.dist_val]
    exact h.dist_lim ha hb
  tile X _ u hu := ⟨_,h.tile X hu,fun _ => f _ _ _ hu⟩
  zero X := ⟨_,h.tile X le_rfl, fun _ => by
    rw [f _ _ _ le_rfl, mul_zero, hl.ghz_zero]; rfl⟩
  prod ha hb := by
    obtain ⟨_,ha,ea⟩ := ha
    obtain ⟨_,hb,eb⟩ := hb
    exact ⟨_,h.prod ha hb, fun _ => by dsimp only; rw [← ea, ← eb]; rfl⟩
  gate e ha := by
    obtain ⟨_,ha,ea⟩ := ha
    exact ⟨_,h.gate e ha, fun _ => by dsimp only; rw [← ea]; rfl⟩

theorem SimultaneousHodgeBounds.step (h : s.SimultaneousHodgeBounds)
    {L H : Type} [Alphabet L] [Alphabet H]
    (e : X ≃ L × H) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    s.Rings (G.bilevel e u v)
      (fun c => AuxiliaryCompletion.put S (F.stepRead c.n e u v)) := by
  simp only [ThermalInput.stepRead, AuxiliaryCompletion.put_run, AuxiliaryCompletion.put_pack]
  exact h.gate e.symm (h.prod (h.tile _ _ hu) (h.tile _ _ hv))

variable {a : ∀ c : G.Cast F (Dome F.C S), AuxiliaryCompletion F.C S (F.page c.n X)} {x : G X}

lemma Rings.balanced (h : s.Rings x a) (c : G.Cast F (Dome F.C S)) :
    Balanced (AuxiliaryCompletion.o F.C S _) (a c) := by
  obtain ⟨b,_,e⟩ := h
  rw [← e]
  exact (b c).balanced

end Glow.Season
end OAI.NumberTheory.Transcendence.PeriodBounds
