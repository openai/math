module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Quill

/-! Matching frames and trajectories for a splitter magazine. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ArithmeticGeometry.Langlands

open Scope Matrix MGL Coil Digit
local notation "sc" => GeneralLinearGroup.scalar
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {i : S.clock.Aux} {d : S.Dial}
variable {A : Type} [CommRing A] {e : A →+* S.E} {f : A →+* AinfC p}
variable {κ : S.E →+* CpUnram p} (B : Gauge (S.aux.dim i + 1) Unit A)
variable {q : l.Quake} {s : Bool}

namespace Dial.Plays

private lemma beater (tag : q.tag (.inr i) = beta p)
    (sq : ∀ a, algebraMap (AinfC p) (FrameC p) (f a) = Viol.coeffMap κ (e a)) :
    q.beater i f B () = mg (Viol.coeffMap κ) (Gauge.map e B ()) *
      gdiag (Quill.focus (beta p).z) := by
  let m : Step (S.aux.dim i + 1) Unit := (q.profile false).step (.inr i)
  unfold Quake.beater
  dsimp only [Pi.mul_apply]
  rw [Quill.diag m rfl rfl, tag]
  congr 1
  ext a b
  exact sq (B () a b)

private lemma frame (h : Plays p d i) (tag : q.tag (.inr i) = beta p)
    (sq : ∀ a, algebraMap (AinfC p) (FrameC p) (f a) = Viol.coeffMap κ (e a))
    (j v : ℝ) (hv : shutter < v) :
    (S.instrument i e B d j).frame κ (v-j) =
      sc _ ((beta p).z ^ d.volume i v) *
        if v ∈ Set.Ioc (d.a₁ i) (d.a₂ i) then contragredient (q.beater i f B ()) else 1 := by
  unfold Viol.frame
  simp only [instrument, Set.mem_Ioc, sub_lt_sub_iff_right, sub_le_sub_iff_right,
    hv, true_and, sub_add_cancel]
  by_cases he : v ≤ d.a₂ i
  · rw [ite_eq_left he, beater B tag sq]
    simpa only [Set.mem_Ioc, apply_ite (mg _), Quill.map_contra, map_one] using
      (Quill.factor (h.early.trans h.late)
        (mg (Viol.coeffMap κ) (Gauge.map e B ())) (beta p).z v).symm
  · have he' : ¬ v ≤ d.extra (.inr i) := fun H => he (H.trans h.late)
    simp [he, Dial.volume, he']

theorem trim (h : Plays p d i) (tag : q.tag (.inr i) = beta p)
    (sq : ∀ a, algebraMap (AinfC p) (FrameC p) (f a) = Viol.coeffMap κ (e a))
    (X : l.Plate q.shape s) (z : X.z (.inr i) = (beta p).z)
    (be : X.aux i = q.beater i f B ()) (j : ℝ) :
    (S.instrument i e B d j).traj κ = X.path d (some i) j := by
  simp only [Viol.traj, Plate.path, Plate.traj, Traj.shift]
  congr 1
  funext u
  let k := after p ((S.instrument i e B d j).lo) u
  let v := u+j+k * logP p
  have ek : after p shutter (u+j) = k := after_move ..
  have hv : shutter < v := ((after_eq p).mp ek).1
  have ev : u + k * logP p = v-j := by unfold v; ring
  rw [h.play X z ek (rfl : v = _), ev, frame B h tag sq j v hv, be]

end Dial.Plays
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
