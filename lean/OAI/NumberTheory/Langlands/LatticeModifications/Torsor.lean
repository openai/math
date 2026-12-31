module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glue
public import OAI.NumberTheory.Langlands.LatticeModifications.FrameAction
public import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect
public import OAI.NumberTheory.Langlands.AG.Torsor

/-! # The frame torsor -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space LatGlue

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B C : CommAlgCat.{0} k} {l m : ℕ∞}

instance : PerfectLocal p (oneFrame p k n l) :=
  inferInstanceAs (PerfectLocal p (LatFr.onPerfect p k n l).space)

instance : IsPerfect p (oneFrame p k n l) := PerfectLocal.isPerfect p

instance [Finite E] : IsPerfect p (frame p k n E l) :=
  PerfectLocal.isPerfect p

variable (p n l) in
/-- The standard frame. -/
def LatFr.standard (R : Type) [CommRing R] [ZeroCast R p] [PerfectRing R p] :
    LatFr p n l R :=
  ⟨Lat.std .., _, (isBC_latEntry _ _).comp (IsBC.equiv (Lat.stdEquiv ..).symm)⟩

lemma oneFrame.zarSurj : ZarSurj (proj p k n l) := by
  apply zarSurj_perfect p
  intro A _ x q
  obtain ⟨s,hs,g,e⟩ := Lat.frame_away x q
  apply Near.of_away hs
  intro B f
  refine ⟨(oneFrame p k n l).map f
    (((LatFr.standard p n l (AwayAlg s)).gauge g).pt), ?_⟩
  rw [Hom.naturality, proj_pt, Space.map_comp, ← e]
  rfl

namespace frame
variable [Finite E]

lemma zarSurj : ZarSurj (proj p k n E l) := by
  intro A x
  have h (i : E) : ZLocal A (fun f ↦
      ∃ y, (oneFrame.proj p k n l).app y = (lat p k n).map f (x i)) :=
    oneFrame.zarSurj (x i)
  apply (ZLocal.all h).mono
  intro B f hf
  choose y hy using hf
  exact ⟨y,funext hy⟩

lemma isTorsor [PerfectLocal p ((jet p k n E l).perfection p)]
    [Zariski ((jet p k n E l).perfection p)] :
    (ac p k n E l).IsTorsor (proj p k n E l) := by
  apply isTorsor_perfect p _ invariant zarSurj
  intro A _ x y e
  obtain ⟨x,rfl⟩ := Frames.pt_bijective.surjective x
  obtain ⟨y,rfl⟩ := Frames.pt_bijective.surjective y
  rw [proj_pt, proj_pt] at e
  obtain ⟨g,hg,hu⟩ := x.existsUnique_act y (Lats.pt_bijective.injective e)
  have bij := PerfectEquiv.proj p (jet p k n E l) A
  obtain ⟨g,rfl⟩ := bij.surjective g
  refine ⟨g, ?_, fun g' h ↦ ?_⟩
  · exact (act_pt ..).trans (congrArg Frames.pt hg)
  · exact bij.injective (hu _ (Frames.pt_bijective.injective ((act_pt ..).symm.trans h)))

end frame
end OAI.NumberTheory.Langlands.LatticeModifications

