module

public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Part

/-! # Detection of seed equations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Filter Probe DG

namespace Studio

variable {ι σ : Type} {U : Studio ι} {L : Lab ι} {b : ℕ}
  [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}

theorem High.positive {P : U.test.Pencil d s} (p : U.High P)
    (Y : Mint U.heart) :
    (Y.metal.portrait d).Positive ((U.film P).post Y.up) where
  live := p
  ok _ := (Y.lift _).2

namespace Valid

-- Control projection costs.
set_option backward.isDefEq.lazyProjDelta false

variable [CanvasLaw] (v : U.Valid L b) (m : Seal.Mode)
include v

theorem tiny : (U.stage L).Tiny m := by
  obtain ⟨_,_,_,_,P,c,p⟩ := v.plank
  have y := U.heart.master.toGood
  exact Scene.tiny_beam c y.metal (p.positive _) (v.beam m y P)

theorem dense {G : Graph} {f : G.Map U.seed}
    (t : ((U.stage L).gen m).Resolves f) :
    (U.stage L).Dense m f :=
  Scene.dense (A := U.stage L) f v.ready (v.tiny m) t

variable {Y : Mint U.heart} {r : ℝ} (y : Y.Good r)
include y

theorem look_draws : U.Draws Y (((U.stage L).gen m).post (U.look Y L m).h) :=
  ⟨(v.toCorrect.shadow y).some.ofIso (Graph.Rep.isoPost (v.look m y).gen.some _)⟩

omit y in
theorem scan : ∃ f : Scan ((U.stage L).gen m) U.roll, f.Detects U.test.high := by

  have y := U.heart.master.toGood
  let Y := U.heart.mint
  let p := U.test.portrait Y.metal
  let F := U.look Y L m
  let x := (U.stage L).gen m
  have k : p.Clean := Test.clean v.rich.resolves
  obtain ⟨a⟩ := v.look_draws m y
  have w := v.look m y
  have j (i) : p.Lit (F.obj (x.obj i)) := k.lit v.toCorrect.positive (a.vertex i)
  change (U.roll.post Y.up).Frame (x.post (F.h ⋙ p.view)) at a
  refine ⟨_,a.scan_detects ?_ v.tail ?_ ?_⟩
  · intro t
    change (F.h ⋙ (U.test.atPacket _ t).h).Additive
    infer_instance
  · intro i l f g e
    exact (v.tiny m).faithful w.runs i l (k.faithful (j i) (j l) _ _ e)
  · intro i l f h
    have : IsIso (F.h.map f) := k.iso (j i) (j l) _ h
    obtain ⟨z,hz⟩ := Scene.tube_nonempty L
    have : F.h.ReflectsIsomorphisms := (w.shows hz).reflectsIsomorphisms
    exact isIso_of_reflects_iso f F.h

end Valid
end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
