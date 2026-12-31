module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Thermal input at station
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Dust Supply Filter

namespace PIT

variable {I : Type} {M : Machine I}

/-- Weave backing the station pages. -/
abbrev Machine.Back (M : Machine I) :=
  ∀ i, Weave (M.N i) _root_.OAI.NumberTheory.Langlands.LatticeModifications.Badge

structure Thermal (s : Station I) (p : Lamps M) (d : Deck s.U) (w : M.Back)
    (r : I → Vacuum.RateCard) (vol : (Col → ℝ) → ℝ) : Prop where
  kit : ∀ᶠ i in s.U.f, d.kit i = s.K i
  grade : ∀ᶠ i in s.U.f,
    Book.Agrees (d.kit i).tokens (M.book i) ((d.tray i).weaveBook (w i))
  flat : ∀ᶠ i in s.U.f, (w i).Flat (d.tray i).badges
  scale : ∀ᶠ i in s.U.f, Scale.Match s.F (d.kit i) (r i).scale (s.s i)
  ready : Vacuum.Ready d s.F r (fun i => (p i).cost) w vol

variable [Vacuum.VacuumKit]

lemma Thermal.positive {s : Station I} {p : Lamps M} {d : Deck s.U} {w : M.Back} {r vol}
    (h : Thermal s p d w r vol) (ne : s.F.Nonempty) :
    Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol := by
  apply (Vacuum.VacuumKit.positive ne h.ready).clone
  filter_upwards [h.kit,h.grade,h.scale] with _ k g u
  rw [←k]
  exact ⟨rfl,u,g⟩

end PIT

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}

abbrev Thermal (x : Years K T) (U : UFrame I) (m : T.Records) (d : Deck U) (F : Face) :=
  PIT.Thermal (m.station U F) (x.lamp m) d

variable [Vacuum.VacuumKit]
variable {x : Years K T} {U : UFrame I} {m : T.Records} {d : Deck U} {F : Face}

lemma Thermal.bright {w r vol} (h : x.Thermal U m d F w r vol) (ne : F.Nonempty) :
    x.Bright U m F :=
  ⟨_,h.positive ne⟩

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
