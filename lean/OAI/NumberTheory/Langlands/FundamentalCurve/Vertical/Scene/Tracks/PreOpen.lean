module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.SceneMaps
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Lines.LinesNear

/-!
# Geometry of a mode change
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {a : Mode}
    {b : Mode} {S : Scene y L a} {U : Scene y L b} (h : S.Good) (k : U.Good)

namespace Scene

variable {ha : a ≤ b} {f : BasedTMap S.F U.F} (hf : S.Tracks U le_rfl ha .id f)

@[instance_reducible] def Tracks.map : BasedMap S.F U.F :=
  { f with
    rank_eq := hf.rank
    deg_eq := fun X => (hf.deg X).trans (by
      have e : (Move.id (T := T) (x := y)).factor = 1 := scale_one
      rw [e,one_mul]) }

include h k hf

theorem Tracks.cut_surjective (X) : Function.Surjective (f.cut (X := X)) := by
  intro q
  obtain ⟨p,r⟩ := (h.shows _).mpr ((k.shows _).mp ⟨q,rfl⟩)
  exact ⟨p,U.see_injective (by rw [hf.cut _,Move.emb_id,r])⟩

theorem Tracks.cutExact : hf.map.CutExact :=
  hf.map.cutExact_of_near h.generates h.lines.near (fun _ p => by
    rw [k.degree _,h.degree _,show hf.map.cut p = f.cut p from rfl, hf.cut _,Move.emb_id])

end Scene

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
