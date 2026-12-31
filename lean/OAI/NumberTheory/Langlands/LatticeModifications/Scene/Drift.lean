module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.At
public import OAI.CategoryTheory.Langlands.StaticAll.Static
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Drift

Criterion to push section arrows back to a smaller layout,
preserving isotypes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory.Langlands

open _root_.CategoryTheory DG Lab

variable {ι : Type} {L : Lab ι}

/-- A seed graph endomorphism acts preserving all isotypes. -/
structure Drift (A : Scene L) (c : Seal.Mode) (f : A.seed.Map A.seed) where
  d : (A.sec c).C ⟶ (A.sec c).C
  drift : A.At c (A.sec c).P.price ((A.gen c).pre f) 1 d
  still : StaticAll d.h

theorem Drift.fixes {A : Scene L} {c : Seal.Mode} {f : A.seed.Map A.seed}
    (w : A.Drift c f) (Y) : Nonempty (w.d.obj Y ≅ Y) :=
  ⟨(w.still.obj Y).some.symm⟩

variable [SealLaw]
    {A B : Scene L} {c : Seal.Mode}
    {f : A.seed.Map B.seed} {g : B.seed.Map A.seed}
    {e : (A.sec c).C ⟶ (B.sec c).C}

namespace Drift

variable (a : A.Ready) (b : B.Ready) (w : B.Drift c (g.comp f))
include a b w

theorem through
    (h : A.At c (B.sec c).P.price ((B.gen c).pre f) 1 e) :
    ∃ s, B.At c (A.sec c).P.price ((A.gen c).pre g) 1 s ∧
      ∀ Y, Nonempty (e.obj (s.obj Y) ≅ Y) := by
  let x := (A.gen c).pre g
  have u : B.At c (B.sec c).P.price (x.post e.h) (1 * 1) w.d := by
    rw [mul_one]
    exact w.drift.of_iso (Graph.Rep.isoPre h.gen.some.symm g)
  obtain ⟨p, t⟩ := b.lift (fun _ hz => a.complete c hz) (fun _ hz => b.complete c hz)
    h.shows u
  let s := B.go c (A.sec c).P.price x
  refine ⟨s, p, fun Y => ⟨?_⟩⟩
  exact ((s.hComp e).app Y).symm ≪≫
    eqToIso (congrArg (fun f => DMap.obj f Y) t) ≪≫ (w.fixes Y).some

theorem points {m n} [Finite ι] (pa : (A.sec c).P.Bench m) (pb : (B.sec c).P.Bench n)
    (h : A.Points c (B.sec c) (.id _) ((B.gen c).pre f) 1 e) :
    let s := B.enter c (A.sec c) (.id _) ((A.gen c).pre g)
    B.Points c (A.sec c) (.id _) ((A.gen c).pre g) 1 s ∧
      ∀ Y, Nonempty (e.obj (s.obj Y) ≅ Y) := by
  have k := Route.enters_id L
  obtain ⟨s, p, t⟩ := through a b w ((Points.iff_at pa pb k).mp h)
  have q := (Points.iff_at pb pa k).mpr p
  dsimp only
  rw [b.enter_eq (a.seated c) pb pa (Chart.admits _ k) q]
  exact ⟨q,t⟩

end Drift
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
