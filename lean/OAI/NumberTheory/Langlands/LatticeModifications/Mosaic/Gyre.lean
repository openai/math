module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Suffusion
public import OAI.NumberTheory.Langlands.AG.Pennon.API
public import OAI.NumberTheory.Langlands.AG.RedCore
public import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.PerfectionClosed
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Universal ratio modification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open QC Pennon

variable [Finite E] [Grass.API]

variable (p k) (a : Mosaic w)

abbrev compass := (a.bearings p k).perfection p

lemma compass_local : PerfectLocal p (a.compass p k) :=
  Pennon.perfectLocal p (a.sextant_bundle p k)

def gyrePred := ptMap (perfection.proj p _) ⁻¹' (a.sound p k)

lemma gyrePred_closed : IsClosed (a.gyrePred p k) :=
  (a.sound_closed p k).preimage (continuous_ptMap _)

/-- The perfect ratio space. -/
abbrev gyre := ((a.compass p k).red (a.gyrePred p k)).space

abbrev needle : a.gyre p k ⟶ a.compass p k := Subsp.ι _

abbrev headingOut : a.gyre p k ⟶ a.bearings p k :=
  a.needle p k ≫ perfection.proj p _

abbrev passage : a.gyre p k ⟶ chain p k w :=
  a.headingOut p k ≫ a.overChart p k

lemma needle_closed : ClosedImm (a.needle p k) :=
  have := a.compass_local p k
  PerfectLocal.red_closedImm p (a.gyrePred_closed p k)

lemma gyre_local : PerfectLocal p (a.gyre p k) :=
  have := a.compass_local p k
  PerfectLocal.red p (a.gyrePred_closed p k)

lemma gyre_sound (x) : ptMap (a.headingOut p k) x ∈ a.sound p k := by
  rw [headingOut,ptMap_comp]
  change ptMap (a.needle p k) x ∈ a.gyrePred p k
  exact (le_of_eq (range_red (a.gyrePred p k))) ⟨_,rfl⟩

omit [Finite E] in
lemma bearings_zariski : Zariski (a.bearings p k) :=
  Pennon.zariski (a.sextant_bundle p k)

lemma gyre_zariski : Zariski (a.gyre p k) :=
  have := a.bearings_zariski p k
  (a.needle_closed p k).affine.representable.relZariski.dom

variable {p k}

lemma gyre_inj [PerfectRing A p] :
    Function.Injective ((a.headingOut p k).app (A := A)) :=
  fun _ _ h => Subtype.ext ((perfection.proj_bijective p).1 h)

lemma gyre_surj [PerfectRing A p] (x : a.bearings p k A)
    (h : ∀ t, point x t ∈ a.sound p k) : ∃ y, (a.headingOut p k).app y = x := by
  obtain ⟨x,rfl⟩ := (perfection.proj_bijective p).2 x
  have := isReduced_of_pfrob_bij p A
  exact ⟨⟨x,(mem_red_iff x).mpr (fun t => show ptMap (perfection.proj p _) (point x t) ∈ a.sound p k
    by rw [ptMap_point]; exact h t)⟩,rfl⟩

lemma gyre_lift [Zariski X] [PerfectLocal p X] (g : X ⟶ a.bearings p k)
    (h : ∀ t, ptMap g t ∈ a.sound p k) : ∃ f, f ≫ a.headingOut p k = g := by
  have := PerfectLocal.isPerfect (X := X) p
  obtain ⟨f,e⟩ := (PerfectLocal.reduced p).exists_red_lift (perfection.homLift p g)
    (T := a.gyrePred p k) (by
      rintro _ ⟨t,rfl⟩
      rw [gyrePred,Set.mem_preimage,← ptMap_comp,perfection.homLift_proj]
      exact h t)
  exact ⟨f,by rw [headingOut,← Category.assoc,e,perfection.homLift_proj]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
