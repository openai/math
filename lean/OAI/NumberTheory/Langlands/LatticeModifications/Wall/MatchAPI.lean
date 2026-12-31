module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail

/-!
# Matching paths interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Scene _root_.OAI.NumberTheory.Langlands.Witt

class MatchAPI : Prop where
  step {p n : ℕ} {E K : Type} [Fact p.Prime] [NontriviallyNormedField K]
      [IsUltrametricDist K] [CompleteSpace K] [CharP K p] [PerfectRing K p]
      (s : Step n E) (t : Tag p K)
      (X : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K))
      {Y} (h : s.Modifies t.merZ (Coset.toMer X) Y) :
      ∃ Z, Coset.toMer Z = Y ∧ s.Modifies t.z X Z
  dock {n} {E} {G : Ground} {F : FieldOver G}
      (d : Dock n E F.osc) (i) :
      (Coset.mk F.osc.WB (d.tail i)).HasMatch
  site {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
      (u : C.MerTune F.osc) (h : ∀ i, (Coset.mk F.osc.WB (u.close i)).HasMatch) :
      ∃ x : C.Strings, ∀ i, (x i).map (C.toMer F.osc i) = (u i).string

variable [MatchAPI]
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

namespace Scene.MerTune

lemma exists_path (u : C.MerTune (F.perf A))
    (h : ∀ z i, (Coset.mk F.osc.WB ((u.map (F.eval z)).close i)).HasMatch) :
    ∃ x : C.Path A, x.tune = u := by
  choose a ha using fun z => MatchAPI.site _ (h z)
  exact ⟨⟨u,a,ha⟩,rfl⟩

lemma Harbor.exists_path {u : C.MerTune (F.perf A)} {r N} (h : u.Harbor r N) :
    ∃ x : C.Path A, x.tune = u := by
  apply u.exists_path
  intro z i
  obtain ⟨d,hd,-⟩ := (h.map (F.eval z)).dock i
  rw [← hd]
  exact MatchAPI.dock d _

end Scene.MerTune

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
