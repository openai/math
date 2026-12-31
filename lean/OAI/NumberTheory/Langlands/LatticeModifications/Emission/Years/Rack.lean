module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Smolder
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Rare.StamenRarity

/-!
# Screened homes sufficient
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open PIT Supply Stamen Sweep DG UpperHalfPlane

lemma tube_exists {F : Face} {w : Qty} (hw : F.supports w)
    {r : F → ℚ} (hr : ∀ i, 0 < r i) :
    ∃ s, Tube (|s|+1) w (F.extend r) := by
  obtain ⟨s,hs⟩ := (Set.finite_range (fun i : F => |w i| / r i)).bddAbove
  have h (i) : |w i| ≤ (|s|+1)*F.extend r i := by
    rw [F.extend_apply]
    split
    · rename_i hi
      rw [← div_le_iff₀ (hr _)]
      exact (hs ⟨⟨i,hi⟩,rfl⟩).trans (by linarith [le_abs_self s])
    · rw [hw _ ‹_›, abs_zero,mul_zero]
  exact ⟨s,tube (fun i => (abs_le.mp (h i)).1) (fun i => (abs_le.mp (h i)).2)⟩

variable {K : Ac.{0}} [Tensor K] {J : Type} {T : Theme J} [Serre.Available.{0}]
    {x : Years K T} {U : UFrame J} {F : Face} {m : T.Records}
    (slits : Set (Scalar (x.pane U).C))

variable {r : F → ℚ} (hr : ∀ i, 0 < r i)
include hr

theorem sifted_mono {s t} (h : |s| ≤ |t|) :
    x.sifted U F m slits (F.extend r) s ⊆ x.sifted U F m slits (F.extend r) t := by
  rintro v ⟨w,i,p,s⟩
  exact ⟨w,i,Tube.mono p (Face.extend_nonneg fun i => (hr i).le) (by linarith),s⟩

variable {s : ℕ → ℕ} (g : x.Gift U F m s)
include g

set_option backward.isDefEq.lazyProjDelta false in
theorem cell_mem_sifted (a : x.raw U F m) :
    ∃ t, (x.matrix U F m).ob ((cpx.ι _).obj a) ∈ x.sifted U F m slits (F.extend r) t := by
  have h : F.supports a.grain.width := a.grown.width.supports
  obtain ⟨t,ht⟩ := tube_exists h hr
  refine ⟨t,Studio.iso_mem_mullion _ _ _ _ _ _ _ ?_
    (Graph.Rep.isoAt g.read.some.symm (Shuttle.index a))⟩
  exact Studio.gen_mem_mullion _ _ _ _ _ _ _ ht

theorem hot_sifted {z} (hz : z ∈ F.cone.tube)
    (dc : ((x.venue U .direct F m).P.price z).DirectComplete)
    (price : ℍ → Price (x.venue U .direct F m).C.triCat)
    (eq : (x.venue U .direct F m).P.price z = price I) :
    HotRack (X := ⟨_,price⟩) (x.sifted U F m slits (F.extend r)) where
  dir a b :=
    ⟨max |a| |b|, sifted_mono slits hr ((le_max_left ..).trans (le_abs_self _)),
      sifted_mono slits hr ((le_max_right ..).trans (le_abs_self _))⟩
  rare v := by
    intro ε he
    refine Rare.scripts (j := x.matrix U F m) _ eq (g.whole hz) dc
      (Rare.cells ?_) v he
    intro a
    have mem := Set.mem_iUnion.mpr (cell_mem_sifted slits hr g a)
    intro _ h
    exact Rare.hit (X := ⟨_,price⟩)
      (test := @Subtype.val _ (⋃ t, x.sifted U F m slits (F.extend r) t)) ⟨_,mem⟩ h

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
