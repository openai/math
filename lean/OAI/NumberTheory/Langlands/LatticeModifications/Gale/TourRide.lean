module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourFare
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourBracket
import OAI.NumberTheory.Langlands.StepOn.Calculus

/-!
# Rides

A ride specifies the warming for one trajectory, by assigning passes
on the slit. A basic (unannotated) ride gives its two shells, its
moment, base and score. A linked pair lifts to a joint pair with
everything preserved.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Digit Real Filter

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

def listen (p : Nat.Primes) (f : ℝ → ℝ) := ∫ u in slit p, exp u * f u

namespace listen

open _root_.MeasureTheory

variable {f g : ℝ → ℝ}

lemma congr (h : Set.EqOn f g (slit p)) : listen p f = listen p g :=
  setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [h hu]

lemma integrable (hf : StepOn f (slit p)) : IntegrableOn (fun u => exp u * f u) (slit p) := by
  have h : IntegrableOn f (slit p) := hf.integrableOn_Ioc
  refine Integrable.bdd_mul (c := 1) h continuous_exp.aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu => by simpa using hu.2

lemma sub (hf : StepOn f (slit p)) (hg : StepOn g (slit p)) :
    listen p (fun u => f u - g u) = listen p f - listen p g := by
  rw [listen, listen, listen, ← integral_sub (integrable hf) (integrable hg)]
  simp_rw [mul_sub]

lemma add (hf : StepOn f (slit p)) (hg : StepOn g (slit p)) :
    listen p (fun u => f u + g u) = listen p f + listen p g := by
  rw [listen, listen, listen, ← integral_add (integrable hf) (integrable hg)]
  simp_rw [mul_add]

lemma bound {C : ℝ} (h : ∀ u ∈ slit p, |f u| ≤ C) :
    |listen p f| ≤ C * logP p := by
  have e : volume.real (slit p) = logP p := by simp [slit, volume_real_Ioc, (logP_pos p).le]
  rw [listen, ← e, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun u hu => ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr hu.2)).trans (h u hu)

end listen

structure Gear where
  k : ℕ
  h : ℝ
  l : ℝ

structure Ride (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  run : ℝ → Pass p ι

namespace Ride

open Pass

variable (r : Ride p ι)

def clasps (u : ℝ) := (r.run u).clasp

structure Valid (z : Traj p ι) (g : Gear) : Prop where
  step : StepOn r.run (slit p)
  pass (u) : u ∈ slit p → (r.run u).Valid g.k g.h g.l
  mid (u) : (r.run u).mid = z.M u

def Plays (d : Pitch p ι) := ∀ u ∈ slit p, ∃ m, (r.run u).Plays m d

def Plain := ∀ u ∈ slit p, (r.run u).Plain

def base := listen p fun u => (r.run u).base

def score := listen p fun u => (r.run u).score

def moment (d : Pitch p ι) := listen p fun u => (r.run u).sound true d

lemma clasp_moment (d) : Clasp.moment r.clasps cell d = r.moment d :=
  listen.congr (f := fun u => (r.clasps u).head.sum cell d) fun _ _ => head_sum ..

lemma clasp_rest (d) :
    Clasp.rest r.clasps cell d = listen p (fun u => (r.run u).sound false d) :=
  listen.congr (f := fun u => (r.clasps u).tail.sum cell d) fun _ _ => tail_sum ..

variable {r} {z : Traj p ι} {g : Gear}

lemma Valid.spine (hv : r.Valid z g) : Grid.Spine cell z g.k r.clasps where
  step := hv.step.map clasp
  fit u hu := (hv.pass u hu).fit
  mid := funext hv.mid
  count u hu := by simpa [clasps, clasp] using (hv.pass u hu).count

lemma Valid.live (hv : r.Valid z g) : r.Plays live :=
  fun u hu => ⟨_, (hv.pass u hu).live⟩

lemma Plays.spaced {d} (hp : r.Plays d) (hv : r.Valid z g) :
    Clasp.Spaced r.clasps cell g.h d :=
  fun u hu => (hp u hu).choose_spec.sorted (hv.pass u hu)

lemma Plain.moment (hp : r.Plain) : r.moment live = r.base :=
  listen.congr fun u hu => (hp u hu).sound

lemma Plain.score (hp : r.Plain) : r.score = 0 := by
  have : r.score = listen p (fun _ => 0) := listen.congr fun u hu => (hp u hu).score
  rw [this]
  simp [listen]

lemma Plays.deviation {d} (hp : r.Plays d) (hv : r.Valid z g)
    (hn : 0 ≤ g.h) (hl : 0 ≤ g.l) :
    |r.moment d - r.base| ≤ Fintype.card ι * (g.h + g.k * g.l) * logP p := by
  rw [moment, base, ←listen.sub (hv.step.map fun w => w.sound true d) (hv.step.map Pass.base)]
  exact listen.bound fun u hu => (hp u hu).choose_spec.deviation (hv.pass u hu) hn hl

def Link (g : Gear) (t : ℝ) (r s : Ride p ι) :=
  ∀ u ∈ slit p, Pass.Link g.l t (r.run u) (s.run u)

variable {s : Ride p ι} {t : ℝ}

lemma Link.base_eq (h : Link g t r s) : r.base = s.base :=
  listen.congr fun u hu => (h u hu).base_eq

lemma Link.fare (h : Link g t r s) (hr : r.Valid z g) (hs : s.Valid z g) (hn : 0 ≤ t * g.l) :
    |s.moment live - r.moment live - (s.score - r.score)| ≤
      g.k * (Fintype.card ι * (t * g.l)) * logP p := by
  let f (w : Pass p ι) := w.sound true live
  let n (w : Pass p ι) := f w - w.score
  rw [moment, moment, score, score, sub_sub_sub_comm,
    ← listen.sub (hs.step.map f) (hs.step.map Pass.score),
    ← listen.sub (hr.step.map f) (hr.step.map Pass.score),
    ← listen.sub (hs.step.map n) (hr.step.map n)]
  exact listen.bound fun u hu => (h u hu).fare (hs.pass u hu) hn

def Recast (r s : Ride p ι) := ∀ u, (s.run u).wipe = (r.run u).wipe

lemma Recast.base (h : r.Recast s) : s.base = r.base :=
  listen.congr fun u _ => by rw [← wipe_base, h u, wipe_base]

lemma Recast.valid (h : r.Recast s) (step : StepOn s.run (slit p)) (hr : r.Valid z g) :
    s.Valid z g where
  step := step
  pass u hu := by
    rw [← wipe_valid, h u, wipe_valid]
    exact hr.pass u hu
  mid u := by rw [← wipe_mid, h u, wipe_mid, hr.mid]

def Joint (g : Gear) (t : ℝ) (r s : Ride p ι) :=
  ∀ u ∈ slit p, Pass.Joint g.l t (r.run u) (s.run u)

lemma Link.mark (h : Link g t r s) (hr : r.Valid z g) (hs : s.Valid z g) :
    ∃ r' s', r.Recast r' ∧ s.Recast s' ∧ Joint g t r' s' ∧
      r'.Valid z g ∧ s'.Valid z g := by
  have lift (x y : Pass p ι) : ∃ x' y' : Pass p ι,
      x'.wipe = x.wipe ∧ y'.wipe = y.wipe ∧
        (Pass.Link g.l t x y → Pass.Joint g.l t x' y') := by
    by_cases f : Pass.Link g.l t x y
    · obtain ⟨a, b, c, d, e⟩ := f.mark
      exact ⟨a, b, c, d, fun _ => e⟩
    · exact ⟨x, y, rfl, rfl, fun h => (f h).elim⟩
  choose A B a b j using lift
  let r' : Ride p ι := ⟨fun u => A (r.run u) (s.run u)⟩
  let s' : Ride p ι := ⟨fun u => B (r.run u) (s.run u)⟩
  have e : r.Recast r' := fun _ => a _ _
  have f : s.Recast s' := fun _ => b _ _
  exact ⟨r', s', e, f, fun u hu => j _ _ (h u hu),
    e.valid (hr.step.map₂ hs.step A) hr, f.valid (hr.step.map₂ hs.step B) hs⟩

open Grid

def shell (r : Ride p ι) (n : ℕ) (d : Pitch p ι) :=
  Clasp.shell r.clasps cell (Grid.top p ι n) (Grid.bot p ι n) d

lemma shell_apply (r : Ride p ι) (n d T) {u} (hu : u ∈ slit p) :
    r.shell n d T u =
      shape (Grid.top p ι n) (Grid.bot p ι n) ((r.run u).mix (T * exp (-u)) d) :=
  Pass.shell _ _ _ _ _ hu

lemma shell_eq (n : ℕ) {d T} (e : ∀ u ∈ slit p,
    (r.run u).mix (T * exp (-u)) d = (s.run u).mix (T * exp (-u)) d) :
    r.shell n d T = s.shell n d T := by
  funext u
  by_cases hu : u ∈ slit p
  · rw [r.shell_apply _ _ _ hu, s.shell_apply _ _ _ hu, e u hu]
  · simp [shell, Clasp.shell, hu]

lemma Recast.shell (h : r.Recast s) (n T) : s.shell n live T = r.shell n live T :=
  shell_eq n fun u _ => by rw [←wipe_mix, h u, wipe_mix]

lemma Recast.moment (h : r.Recast s) : s.moment live = r.moment live :=
  listen.congr fun u _ => by rw [← wipe_sound, h u, wipe_sound]

lemma Joint.shell (h : Joint g t r s) (hr : r.Valid z g) (hs : s.Valid z g)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (n) {T} (hn : 0 ≤ T) (hT : g.h + g.h ≤ T) :
    r.shell n (chord t t) T = s.shell n (chord t t) T :=
  shell_eq n fun u hu => (h u hu).mix_eq (hr.pass u hu) (hs.pass u hu)
    ((hr.mid u).trans (hs.mid u).symm) ht
    (hT.trans (le_mul_of_one_le_right hn (one_le_exp (neg_nonneg.mpr hu.2))))

def Marked (r : Ride p ι) (g : Gear) (t : ℝ) := ∀ u ∈ slit p, (r.run u).Marked g.l t

lemma Joint.left (h : Joint g t r s) : r.Marked g t := fun u hu => (h u hu).left
lemma Joint.right (h : Joint g t r s) : s.Marked g t := fun u hu => (h u hu).right

lemma Marked.play (hm : r.Marked g t) (hr : r.Valid z g) (ht : 0 ≤ t)
    {s} (hs : s ∈ Set.Icc (-1:ℝ) 2) : r.Plays (chord t s) :=
  fun u hu => ⟨_, (hm u hu).chord (hr.pass u hu) ht hs⟩

lemma Marked.jump (hm : r.Marked g t) (hr : r.Valid z g) (hn : 0 ≤ t * g.l)
    {u} (hu : u ∈ slit p)
    {a} (ha : a ∈ (r.clasps u).hot ++ (r.clasps u).cold) (i) :
    |live a i - chord t 0 a i| ≤ t * g.l := by
  obtain ⟨b, x⟩ := a
  have hx := (mem_rib _ (b := b)).mp ha
  rw [chord_zero]
  exact Pass.jump ((hm u hu).mark x hx) ((hr.pass u hu).air x hx) hn b i

end Ride

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
