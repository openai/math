module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ReroleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Reduction of role enlargement to resolution
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open _root_.CategoryTheory DG

/-- If a seed map resolves, then its extension at constant price is iso.
Cf. Scene.dense. -/
theorem iso_of_resolves [SealLaw]
    {ι : Type} {L : Lab ι} {A B : Scene L} {c : Seal.Mode}
    {f : A.seed.Map B.seed} {e : (A.sec c).C ⟶ (B.sec c).C}
    (a : A.Ready) (b : B.Ready) (t : A.Tiny c)
    (k : A.At c (B.sec c).P.price ((B.gen c).pre f) 1 e)
    (r : (B.gen c).Resolves f) : IsIso e := by
  have := (k.shows (tube_nonempty L).choose_spec).reflectsIsomorphisms
  obtain ⟨Z,⟨u⟩,⟨v⟩⟩ := r.complete _ _ k.gen.some (t.faithful k.shows)
  exact a.iso_of_split b f k _ u v

end OAI.NumberTheory.Langlands.LatticeModifications.Scene

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts} {c : Seal.Mode}
  {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}

theorem Enlarges.iso_of_resolves [SealLaw] [DayLaw] [EnlargeLaw] [CanvasLaw] [CastLaw]
    (h : x.Enlarges U a b p s F m)
    (r : (((x.resize b).scene U F m).gen c).Resolves
      ((h.toGrowth.includes F m).seeds F.plainHead.eff)) :
    IsIso (x.enlarge U a b c F m) := by
  obtain ⟨_,ha⟩ := h.src
  obtain ⟨_,hb⟩ := h.tgt
  have A := ha.lights c
  have B := hb.lights c
  refine Scene.iso_of_resolves A.ready B.ready (ha.prod.valid.tiny c) ?_ r
  exact (Scene.Points.iff_at A.staffed.bench B.staffed.bench (Lab.Route.enters_id _)).mp
    (h.points c)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
