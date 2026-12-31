module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Concert

/-!
# Frobenius and small left changes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F}

section

variable (C) (i : R.I) {s : ℝ}

local notation "φ" => Tags.F (C.merTags Q i)
local notation "F'" => Tags.F (C.overTags Q i)
local notation "M" => Gauge R.n R.E Q.MF
local notation "G" => Gauge.map MF.of

private lemma shift (g : Gauge R.n R.E Q.Frame) : G (F' g) = φ (G g) :=
  (C.toMer Q i).F _

lemma beat_F {x y : M} (h : x.Beat y s) (hs : 0 < s) :
    (φ x).Beat (φ y) (R.p*s) := by
  obtain ⟨g,e,hg⟩ := Gauge.beat_frame.mp h
  refine Gauge.beat_frame.mpr ⟨F' g, by rw [shift,← map_mul,e], ?_⟩
  simpa using (C.depthOK Q i).F_congr hs hg

lemma pole_F {x : M} (h : x.Pole s) : (φ x).Pole (R.p*s) := by
  have key (a : Q.MF) (ha : ‖a‖ ≤ Real.exp s) :
      ‖MF.frob a‖ ≤ Real.exp (R.p*s) := by
    rw [MF.norm_frob,Real.exp_nat_mul]
    gcongr
  exact ⟨fun _ _ _ => key _ (h.1 ..),by rw [← map_inv]; exact fun _ _ _ => key _ (h.2 ..)⟩


lemma beat_solve {x b : M} (hs : 0 < s) (h : x.Beat (φ x * b) s) :
    ∃! y, x.Beat y s ∧ y = φ y * b := by
  obtain ⟨g,e,hg⟩ := Gauge.beat_frame.mp h
  have hu := (C.depthOK Q i).solve hs g 1 (by simpa)
  obtain ⟨a,ha,ea⟩ := hu.exists
  have eq (a) : G (F' a * g) * x = φ (G a * x) * b := by
    rw [map_mul,shift,map_mul,mul_assoc,e,mul_assoc]
  refine ⟨G a * x, ⟨Gauge.beat_frame.mpr ⟨a,rfl,ha.symm⟩,by rw [← eq,ea]⟩, ?_⟩
  rintro y ⟨hy,ey⟩
  obtain ⟨a',rfl,h'⟩ := Gauge.beat_frame.mp hy
  rw [← eq] at ey
  rw [hu.unique (y₁ := a') ⟨h'.symm,Gauge.map_injective MF.of_injective
    (mul_right_cancel ey).symm⟩ (y₂ := a) ⟨ha,ea⟩]

end

namespace MerTune.Touch

variable {u : C.MerTune Q} {v : C'.MerTune Q} {C'' : Scene S F} {w : C''.MerTune Q}

lemma symm (h : u.Touch v) : v.Touch u :=
  fun i => let ⟨_,hs,e⟩ := h i; ⟨_,hs,e.symm⟩

lemma trans (h : u.Touch v) (k : v.Touch w) : u.Touch w :=
  fun i =>
    let ⟨_,hs,e⟩ := h i
    let ⟨_,ht,f⟩ := k i
    ⟨_,lt_min hs ht,(e.mono (min_le_left ..)).trans (f.mono (min_le_right ..))⟩

lemma map {Q' : Osc F} (h : u.Touch v) (f : Q.Hom Q') : (u.map f).Touch (v.map f) :=
  fun i => let ⟨_,hs,e⟩ := h i; ⟨_,hs,e.map _ f.mf_bound⟩

lemma rigid {x y : C.MerTune Q} (h : x.Touch y) (he : x.data = y.data) : x = y := by
  refine MerTune.ext he (funext fun i => ?_)
  obtain ⟨s,hs,h⟩ := h i
  have hu := beat_solve C i hs (by rw [← (x i).lang]; exact Gauge.Beat.refl _ _ :
    (x i).close.Beat ((C.merTags Q i).F (x i).close * (C.merTags Q i).trip (x i).data) s)
  refine hu.unique ⟨Gauge.Beat.refl ..,(x i).lang⟩ ⟨h,?_⟩
  rw [show (x i).data = (y i).data from congrFun he i]
  exact (y i).lang

end MerTune.Touch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
