module

import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Pane

/-!
# Arbitrary packet resolution along a deferred light
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open CategoryTheory.Functor

-- Avoid backtracking across deferred composites
set_option backward.isDefEq.lazyProjDelta false

variable {ι κ σ : Type} {L : Lab ι} {K : Lab κ}
  {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
  {p : Route ι κ} {r : ℝ}

variable {U : Studio κ} {m : Seal.Mode} {Y : Mint U.heart}

theorem seenIso (ranked : U.test.Ranked) {a b : U.test.Packet}
    (l : U.test.label a = U.test.label b)
    (r : U.test.rank a = U.test.rank b) :
    Nonempty (U.seen K m Y a ≅ U.seen K m Y b) :=
  (ranked.iso l r).map fun i =>
    isoWhiskerLeft ((U.look Y K m).h ⋙ underlying U.test.T Y.metal.C)
      ((evaluation ..).mapIso i)

variable [Fintype σ] [RoofLaw] [PackLaw]

theorem resolve (P : U.test.Pencil d t)
    (ranked : U.test.Ranked) (u : Y.metal.Good)
    (h : Light.Softly ((U.stage K).sec m) (U.lamp K m Y P) t r)
    (v : ((U.stage K).sec m).License L p)
    (e : ∀ z, t.route z = p (s.route z)) (c : s.Covers L)
    (x : σ → ℚ) {a : U.test.Packet}
    (l : U.test.label a = t.label x) (one : U.test.rank a = 1) :
    let V := (U.stage K).sec m
    let j := U.lamp K m Y P

    Nonempty ((V.delay L p).h ⋙ Light.trace (Light.defer L V p j) (bundle d x)
        ≅ U.seen K m Y a ⋙ (silverIn Y.metal).h) := by
  intro V j
  let b := bundle d x
  let i : U.seen K m Y (P.f.obj b) ≅ U.seen K m Y a :=
    (seenIso ranked ((P.label x).trans l.symm) ((P.rank x).trans one.symm)).some
  let k := silverIn Y.metal
  refine ⟨?_ ≪≫ Light.tracePost (N := silver Y.metal) j k b ≪≫
    isoWhiskerRight (U.lampTrace K m Y P b ≪≫ i) k.h⟩
  suffices eq : Light.post (N := silver Y.metal) j k =
      V.delay L p ≫ Light.defer L V p j by
    rw [eq]
    exact isoWhiskerRight ((V.delay L p).hComp _).symm ((silver Y.metal).atLine b)
  exact (h.delay v e u c).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
