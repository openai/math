module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style.Sky

/-!
# Activation of the interpolation and Era properties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}


namespace Style

open Cyc Scope.Quake

def motif (s : Style S) (p : Nat.Primes) : S.clock.Panel → Motif p
  | .inl i => if s.J i then .moving 0 else .fixed (Coil.beta p)
  | .inr _ => .fixed (Coil.beta p)

lemma at_motif (s : Style S) (p : Nat.Primes) (n i) :
    s.wind p n i = (s.motif p i).base n := by
  rw [wind_eq]
  cases i with
  | inl _ =>
    rw [colors, motif]; split
    · simp [Motif.base, Motif.moving]
    · rfl
  | inr _ => rfl

lemma Ready.engine {s : Style S} (h : s.Ready l) {d : ℝ} (hd : d ≤ v (base p 0)) :
    Nonempty (Engine s.a (s.wind p) d) :=
  ⟨{
    motif := s.motif p
    assoc n i := by rw [at_motif]; exact Motif.assoc ..
    frozen := ∅
    concord := by simp [QuakeShape.Concord, show _ = _ from h.ordinary]
    freeze := by simp
    c := 1
    positive := zero_lt_one
    supports := by
      rintro (i|i)
      · rw [motif]; split
        · simp [Motif.Supports, Motif.moving]
        · exact trivial
      · exact trivial
    retains := by rw [one_mul]; exact hd
  }⟩

end Style

open ArithmeticShtukas Dawnfold Slot Legation
open scoped Ac
variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {X W : WireSys B.N}
variable {I : Type}

namespace View

variable {v : View S X W} {r : Rower S X W}


lemma Drives.raises (h : v.Drives r) (U : UFrame I) (x) {dc}
    (lo : dc ≤ Cyc.v (Cyc.base r.o.p 0)) : (r.pool v.style x I).Raises U dc := by
  obtain ⟨_,_,sp,ad,mat⟩ := h.hot
  exact ⟨_,_,sp,ad,.of_forall fun _ _ z =>
    ⟨fun _ => rfl, fun _ _ => rfl, h.ready.engine lo, mat z⟩⟩

lemma Drives.sailing {f x} (h : v.Drives r) (c : v.style.Clear r.o.p f x) :
    v.Sailing r f x := by
  have late {I} (U : UFrame I) :
      Tendsto (fun i => i.2) ((r.pool v.style x I).far.during U).f atTop := by
    intro _ h
    exact U.eventually_bind.mpr (.of_forall fun _ => night_late h)
  have pos := (Cyc.good_base r.o.p 0).vpos
  exact {
    toSky := h.ready.sky c
    ready := h.ready
    floats _ := ⟨h.aligns.valid,h.aligns.shows⟩
    docked _ := {
      valid := Mission.valid_stationary ..
      site := rfl
      shows z := funext fun _ => h.aligns.zero z
    }
    raises U := ⟨_,pos,h.raises U x le_rfl⟩
    raises_zero U := h.raises U x pos.le
    polar U := {
      works := .of_forall fun _ => h.aligns.valid
      climate := h.ready.climate c (late U)
      fits := h.ready.fits_mist c
      halo _ _ := h.ready.halo
      sharp := .of_forall fun _ => (h.ready.sky c).climate.venue
    }
    fitting U := h.ready.fitting c (late U)
  }

end View

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
