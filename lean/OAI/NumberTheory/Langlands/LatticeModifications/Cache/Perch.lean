module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Config
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet

/-!
# Pointer into the cache

A configuration with frame, two faces and choice of record
tracked in the type. (E.g. faces `t.fx` and `t.fy` from a Stereo twin.)
Below cuisine. No threshold, recipe, etc.

X and Y use the layouts A and B; Z is X with extra seed-region
space. All at direct seals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open Supply PIT Emission DG _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}

/-- Configuration locked to a pointer. -/
structure Perch (x : Years K S) (U : UFrame I) (F G : Face) (m : S.Records)
    extends Config x

variable {x : Years K S}

/-- Apply configuration at a station. -/
abbrev Config.atPair (h : Config x) (U : UFrame I) (F G : Face) (m : S.Records) :
    Perch x U F G m := ⟨h⟩

namespace Perch
variable {U : UFrame I} {F G : Face} {m : S.Records}
variable (h : Perch x U F G m)

/-- Layouts and year eligibility (the grown conditions use **mother** years). -/
structure ValidAt (p : x.Buttons) (s : ℕ → ℕ) : Prop where
  layout : h.Valid U
  fx : x.Grown U p s F m
  fy : x.Grown U p s G m


namespace ValidAt

variable {h} {p : x.Buttons} {s : ℕ → ℕ} (v : h.ValidAt p s)
include v

lemma gx : h.ex.Grown U p s F m :=
  let ⟨_,g⟩ := v.fx
  ⟨_,g.resize _ v.layout.xok⟩

lemma gy : h.ey.Grown U p s G m :=
  let ⟨_,g⟩ := v.fy
  ⟨_,g.resize _ v.layout.yok⟩

lemma gz : h.ez.Grown U p s F m :=
  let ⟨_,g⟩ := v.fx
  ⟨_,g.resize _ v.layout.zok⟩

end ValidAt

variable [Serre.Available.{0}]

abbrev vX := h.ex.venue U .direct F m
abbrev vY := h.ey.venue U .direct G m
abbrev vZ := h.ez.venue U .direct F m

abbrev X := h.vX.C
abbrev Y := h.vY.C
abbrev Z := h.vZ.C

abbrev billX : Playbill (x.machine m) Idle F := (h.ex.stage U).bill F m
abbrev billY : Playbill (x.machine m) Idle G := (h.ey.stage U).bill G m
abbrev billZ : Playbill (x.machine m) Idle F := (h.ez.stage U).bill F m

abbrev hedgeX : Hedge (x.machine m) := (h.ex.stage U).hedge m F
abbrev hedgeY : Hedge (x.machine m) := (h.ey.stage U).hedge m G
abbrev hedgeZ : Hedge (x.machine m) := (h.ez.stage U).hedge m F

abbrev tX := h.billX.test
abbrev tY := h.billY.test

/-- Admissible aglet for Y; seen as a grain with trivial auxiliary. -/
abbrev Moon (l : Aglet I) : Prop := h.hedgeY.Ready l


variable (D : Mint ((x.viewer m).reader (D := Idle) U).heart)

abbrev glanceX : h.X ⟶ h.tX.Rep D.metal.C :=
  h.billX.studio.look D F.cone .direct

abbrev glanceY : h.Y ⟶ h.tY.Rep D.metal.C :=
  h.billY.studio.look D G.cone .direct

end Perch

/-- Pull back the configuration pointwise. -/
abbrev Config.pull (h : Config x) {J : Type} (f : J → I) : Config (x.pull f) where
  A j := h.A (f j)
  B j := h.B (f j)
  gap j := h.gap (f j)
  gapX j := h.gapX (f j)


end OAI.NumberTheory.Langlands.LatticeModifications.Cache
