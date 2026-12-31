module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Reprint
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.LagVerdict
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Pre-lag RR certification

A template with the given starting colors. Under a
mission to even a varying offset and through arbitrary laps,
RR is certified in the rank units and calibrated degree at those
starting colors (computed equivalently by putting the moved
references back in).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open LatticeModifications Supply
open Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

open Supply
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

/-- Rank unit of letters at a schedule. -/
def gradeUnit (q : Gears) (s : Schedule c) (w : Sigils) :=
  w.forget.unit q s Badge.chip w.micro

omit [GenericKit] [VelocityKit] in
lemma gradeUnit_pos (q : Gears) (s : Schedule c) (w : Sigils) :
    0 < gradeUnit q s w :=
  Badges.unit_pos ..

/-- RR-test discrepancy, for an observed rank h. -/
def grade (q : Gears) (s : Schedule c) (w : Sigils) (h : ℝ) :=
  h / gradeUnit q s w - s.harvest w.forget

omit [GenericKit] [VelocityKit] in
lemma Mounts.grade_scale {p : Nat.Primes} {k : S.Scope p} {t : Terrain k y}
    {a : S.Leg → ℝ} {θ : Col → S.clock.Color}
    (m : Mounts t a θ)
    (q : Gears) (w : Sigils) (h : ℝ) :
    grade q (template θ) w h =
      grade q t.sched w h / volumes S.clock w.forget a := by
  rw [grade, gradeUnit, m.unit, m.harvest, ← div_div, ← sub_div]
  rfl

variable {L : Loupe I} {f : Face} {t : Terrain l y} {A : Badges}
variable (θ : I → Col → S.clock.Color) {a : I → S.Leg → ℝ} {r₀ : S.Leg → ℝ}

omit [VelocityKit] in
lemma template_test {T : I → Terrain l y} {h : I → ℝ}
    (lim : Tendsto a L.f (𝓝 r₀))
    (m : ∀ i, Mounts (T i) (a i) (θ i))
    (rr : Tendsto (fun i =>
      h i / (T i).unit B.gears (L.letters A i) - (T i).sched.harvest A)
      L.f (𝓝 0)) :
    Tendsto (fun i => grade B.gears (template (θ i)) (L.letters A i) (h i)) L.f (𝓝 0) := by
  have vol : Continuous (volumes S.clock A) :=
    continuous_finsetProd _ fun _ _ => S.clock.continuous_vol
  have tvol := (vol.tendsto _).comp lim
  have e := rr.div tvol (volumes_pos ..).ne'
  rw [zero_div] at e
  refine e.congr fun i => ?_
  rw [(m i).grade_scale, grade, Loupe.forget_letters]
  rfl

lemma Verdict.grade_test {T : I → Terrain l y} {cut : ∀ i, o.Cuts S (L.letters A i)}
    (h : Verdict L f T t A cut)
    (lim : Tendsto a L.f (𝓝 r₀)) (m : ∀ i, Mounts (T i) (a i) (θ i)) :
    Tendsto (fun i => grade B.gears (template (θ i)) (L.letters A i) (rk (cut i))) L.f (𝓝 0) :=
  template_test θ lim m h.rr

variable {X : I → WireSys B.N} {r : Mission.Run X o l y}
    {pre : ∀ i, B.Cuts S (X i) (L.letters A i)}

theorem LagVerdict.grade_pre (h : LagVerdict L f r t A pre)
    (lim : Tendsto a L.f (𝓝 r₀))
    (m : ∀ j, Mounts (r.site j) (a j.1) (θ j.1)) :
    Tendsto (fun i => grade B.gears (template (θ i)) (L.letters A i) (rk (pre i))) L.f (𝓝 0) := by
  rw [Loupe.f, ← (r.down L.frame).map_eq, tendsto_map'_iff]
  exact template_test (L := L.during r) (fun j => θ j.1)
    (lim.comp (r.down L.frame).tendsto) m h.rr

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
