module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Program

/-!
# Watching

Small helpers to verify the anchor is on an orbit through the
support of a given slot.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open _root_.MeasureTheory

variable {K : Sky} {p : Nat.Primes} {d d' : Arc} {F G : Profile K.G}

namespace Watches

open ArithmeticIntersections

theorem mono (h : Watches K p d F) (le : G.toFun ≤ᵐ[K.κ] F) : Watches K p d G := by
  filter_upwards [h, le] with z hz l n
  exact hz (((G.nonneg z).lt_of_ne n.symm).trans_le l).ne'

theorem add (f : Watches K p d F) (g : Watches K p d G) : Watches K p d (F + G) := by
  filter_upwards [f,g] with z hz k n
  by_cases h : F z = 0
  · exact k (by simpa [h] using n)
  · exact hz h

theorem sup (f : Watches K p d F) (g : Watches K p d G) : Watches K p d (F ⊔ G) := by
  filter_upwards [f,g] with z hz k n
  by_cases h : F z = 0
  · exact k (fun e => n (by simp [h,e]))
  · exact hz h

theorem up (h : Watches K p d F) (le : d ≤ d') : Watches K p d' F := by
  filter_upwards [h] with z hz n
  obtain ⟨i,ha,hb⟩ := hz n
  refine ⟨i, ?_, ?_⟩
  · simpa only [pitched,FBand.shift] using lt_of_le_of_lt
      (add_le_add (show d'.lo ≤ d.lo from le.1) le_rfl) ha
  · exact hb.trans (add_le_add le.2 le_rfl)

theorem pitch (h : Watches K p d F) (i : ℤ) :
    Watches K p (pitched p d i) F := by
  filter_upwards [h] with z hz n
  obtain ⟨j,hj⟩ := hz n
  exact ⟨-i+j, by rwa [← pitch_add, add_neg_cancel_left]⟩

theorem of_pitch (i) (h : Watches K p (pitched p d i) F) :
    Watches K p d F := by simpa [← pitch_add] using h.pitch (-i)

theorem box_support (b : Box) {z : K.Z} (n : b.profile z ≠ 0) :
    z.1.toAdd ∈ b.band.region := by
  by_contra hz
  apply n
  rw [Box.profile,Box.bar,Profile.bar_notMem]
  exact fun h => hz h.1

theorem box (K : Sky) (p) (b : Box) :
    Watches K p b.band b.profile :=
  .of_forall fun _ n => ⟨0, by simpa using box_support b n⟩

theorem box_pitch (K : Sky) {b : Box} {i} (e : b.band = pitched p d i) :
    Watches K p d b.profile :=
  of_pitch i (e ▸ box K p b)

end Watches
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
