module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Timbre
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Instrument
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Glove
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Trim
import OAI.NumberTheory.Langlands.LatticeModifications.Shear

/-! Reading an auxiliary instrument. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Scope Matrix MGL Coil Digit
local notation "sc" => GeneralLinearGroup.scalar
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {i : S.clock.Aux} {d : S.Dial}
variable {A : Type} [CommRing A] {e : A →+* S.E} {f : A →+* AinfC p}
variable (B : Gauge (S.aux.dim i + 1) Unit A)
variable {q : l.Quake} {s : Bool}

theorem step_instrument (j : ℝ) : (S.instrument i e B d j).Step := by
  let jumps := (StepOn.mem_Iic (s := Set.univ) (d.a₁ i - j)).pair
    ((StepOn.mem_Iic (d.a₂ i - j)).pair (StepOn.mem_Iic (d.extra (.inr i) - j)))
  constructor
  · refine (jumps.mono (Set.subset_univ _)).of_fiber ?_
    intro x _ y _ eq
    simp only [Set.mem_Iic, le_sub_iff_add_le, Prod.mk.injEq] at eq
    simp only [instrument, Set.mem_Ioc, ← not_le, eq.1, eq.2.1]
  · refine (jumps.mono (Set.subset_univ _)).of_fiber ?_
    intro x _ y _ eq
    simp only [Set.mem_Iic, le_sub_iff_add_le, Prod.mk.injEq] at eq
    funext r
    simp only [instrument, auxBeat, eq.1, eq.2.1, eq.2.2]

theorem Dial.Plays.grip [HaveKinematics] (h : Plays p d i) (j : ℝ) (x : q.Site s)
    (inlay : S.Inlay l e f) (tag : q.tag (.inr i) = beta p)
    (aux : x.string.aux i = Coset.mk _ (q.beater i f B)) :
    (S.instrument i e B d j).Reads l (x.path d (some i) j) := by
  let X : l.Plate q.shape s := { x.plate with aux := Function.update x.plate.aux i (q.beater i f B ()) }
  have be : X.aux i = q.beater i f B () := Function.update_self ..
  have xp : q.Presents X x.string := by
    have h : q.Presents x.plate x.string := q.presents_plate ..
    refine ⟨h.z, h.vertex, fun k => ?_⟩
    by_cases hk : k = i
    · subst k
      rw [aux, be]
    · have : X.aux k = x.plate.aux k := Function.update_of_ne hk ..
      rw [this]
      exact h.aux k
  constructor
  · simp only [instrument]; linarith [h.snd]
  · simp only [instrument, Plate.auxΛ, Period.fromAdele, Rep.padic_oo]
  · intro u _
    simp only [instrument]
    split
    · change Same (mg _ (contragredient (mg e (B ())))) _
      rw [← Quill.map_contra]
      exact inlay.velvet.same _
    · rw [map_one]
  · obtain ⟨κ,hκ,sq⟩ := inlay.square
    refine ⟨κ, hκ, ?_⟩
    have z : X.z (.inr i) = (beta p).z := by rw [xp.z, tag]
    rw [h.trim B tag sq X z be]
    exact l.kinematics.repr xp x.toAuto_base _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
