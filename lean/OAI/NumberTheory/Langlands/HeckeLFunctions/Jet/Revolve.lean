module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cart
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Glint
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.Multi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Valid.DockAir
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Drive

/-!
# Turning glints into seeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Tower Forms Pairing Detection

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

abbrev parallax (L : T.Level) : (booth L).Shift B.R.view :=
  ⟨(L.horiz false).realize.emb⟩

section

variable [ResolutionAPI false]
  {n : ℕ} {M : Mosaic T n} (F : Fan.Chart T n) {D : Dock T B.k} (h : D.Valid)
  {i : Fin n} (s : Stand M i)
include h

private lemma single {X} (f : (booth (apex T)).A X X)
    (hf : D.U.W.rat ((parallax (apex T)).arr f)) :
    (D.venue M F).Single i (s.x.j.arr f) ((parallax (apex T)).arr f) := by
  have back : ((apex T).horiz false).emb (h.ugraph hf) =
      (booth (apex T)).graph f :=
    (parallax (apex T)).e.injective <|
      (((apex T).D.sub.horiz_valid false (by simp)).realize_cut (h.ugraph hf)).trans
        ((parallax (apex T)).graph _).symm
  have eq : M.incl (T.axis i (h.ugraph hf)) = M.S.graph (s.x.j.arr f) := by
    rw [← s.pose, M.back, back, s.x.j.graph]
  unfold Studio.Venue.Single Panorama.Tracks
  rw [← eq]
  exact h.sees_axis i hf

private def axle : Axle (D.venue M F) (tint (apex T)) (parallax (apex T)) i where
  R := s.R
  A := s.P
  x := s.x
  gray := s.gray
  cost f := by
    unfold Paint.cost
    rw [s.hue]
  single f := single F h s f

end

variable [SecondCountableTopology T.K] [Division] [Algebra K0 B.k]
  [Points B.k] [Points.FramesAPI B.k]

/-- Last focusing condition. -/
abbrev Zoom (L : T.Level) [L.Supply] {H} (m : Metering (kit L H)) : Prop :=
  Spins (parallax L) (enamel B) (tint L) (album L) (studio L H) m

theorem revolve [ResolutionAPI false] [(apex T).Supply]
    {H} {m : Metering (kit (apex T) H)}
    (s : Zoom (apex T) m) (g : Glows T) :
    ManySeeds T m := by
  intro r _ _ M F _ _ a
  refine drives r.studio a.toSync s ?_
  intro i j ne
  obtain ⟨x,y,f⟩ := g M i j ne
  exact ⟨axle F r.toValid x, axle F r.toValid y, f⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
