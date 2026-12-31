module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Pencil

/-! # Reel with tag witnesses -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory Probe

variable {I : Type}

/-- A reel with tags. -/
structure Ruler (M : Machine I) (D T : Type) [SmallCategory T] where
  reel : Emission.Reel M T
  tag : T → Entry I D

namespace Ruler

variable {M : Machine I} {D T ι : Type}

section

variable [SmallCategory T] (a : Ruler M D T)

def sheet (t : T) : Sheet M.N D :=
  ⟨a.reel.packet t, a.tag t⟩

variable [AddCommGroup D] (e : Edict M D ι)

def Accepts : Prop :=
  ∀ t, e.program.ok (a.sheet t)

def packet (h : a.Accepts e) (t : T) : e.Packet :=
  ⟨_, h t⟩

def send (h : a.Accepts e) {t u} (f : t ⟶ u) :
    a.packet e h t ⟶ a.packet e h u :=
  e.program.arrow _ _ (a.reel.map f)

structure Runs : Prop where
  accepts : a.Accepts e
  go {t u} (f : t ⟶ u) :
    e.program.Go false (a.sheet t) (a.sheet u) (a.reel.map f)
  id (t) : a.send e accepts (𝟙 t) = 𝟙 _
  comp {t u v} (f : t ⟶ u) (g : u ⟶ v) :
    a.send e accepts (f ≫ g) = a.send e accepts f ≫ a.send e accepts g

def pipe (h : a.Runs e) : T ⥤ e.program.test.Packet where
  obj := a.packet e h.accepts
  map := a.send e h.accepts
  map_id := h.id
  map_comp := h.comp

end

variable [AddCommGroup D] {σ : Type} [Finite σ] {d : σ → ℕ}
    (a : Ruler M D (Line ℚ d)) (e : Edict M D ι)

structure Calibrated (s : Lab.Stencil σ ι) : Prop extends a.Runs e where
  add : (a.pipe e toRuns).Additive
  rank (x) : e.program.test.rank ((a.pipe e toRuns).obj (bundle d x)) = 1
  label (x) : e.program.test.label ((a.pipe e toRuns).obj (bundle d x)) = s.label x
  koszul (x i) {h : ℚ} (hh : 0 ≤ h) :
    e.program.test.null (Cube.tot (Probe.koszul d x i hh ⋙ a.pipe e toRuns))

variable {a e} {s : Lab.Stencil σ ι}

def Calibrated.pencil (k : a.Calibrated e s) : e.program.test.Pencil d s where
  f := a.pipe e k.toRuns
  add := k.add
  rank := k.rank
  label := k.label
  koszul := k.koszul

end Ruler
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
