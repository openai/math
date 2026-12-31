module

public import OAI.NumberTheory.Langlands.LatticeModifications.Playlist
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Tree
public import OAI.NumberTheory.Langlands.LatticeModifications.Statistic

import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank

/-!
# Offers by finite-duration clipped prefixes

For one pose, tensor rectangle of clipped played lattices in the
local system, then prefix and join over array. These are scalar bounded,
so are actual arithmetic lattices (in a valid base). Cost: evaluated
length, with continuity and exact mean formula.

Use on route tiers per comparison API, where eventually
the recorded states are regular and given by the waveform
recipe at every evaluation (not epsilon fallback).
Duration parameter here in price time, i.e. D₀/M².
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open ArithmeticIntersections Arith EN _root_.MeasureTheory

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R) {p : Nat.Primes}

abbrev reg := (f.lift.regs 1).toSGFun
abbrev Room (p) (A) := (B.prime p).system (f.lift.row 1 A)

section
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable {m : Micro}

def tail {l : m.Leaf} (x : Chip) (s : h.Songs p m l) (q t : ℝ) :
    Room f p (h.leafLab R x m l) :=
  let z := f.lift.loc 1 _ (f.recorded x s t)
  clip 0 (shift z (-((m.peak ^ 2 + q) * t))) (m.M * t)

def chip (x : Chip) (u : TrimBits) (s : ∀ l, h.Songs p m l) (q t : ℝ) :
    Room f p (h.keptLab R x m u) :=
  batch (reg f) (fun l => tail f x (s l) (m.fee q l) t) (u.leaves m)

lemma tail_bound {l : m.Leaf} (x : Chip) (s : h.Songs p m l) (q t) :
    IsScalarBound 0 (tail f x s q t) :=
  clip_bound ..

lemma chip_bound (x : Chip) (u : TrimBits) (s : ∀ l, h.Songs p m l) (q t) :
    IsScalarBound 0 (chip f x u s q t) :=
  batch_bound _ _ (fun _ => tail_bound ..) _

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    (r : Station I l y) (A : Badges) (d : I → Badge → ℝ)

def Long (W : I → ℝ) (d : I → Badge → ℝ) : Prop :=
  ∀ i b, b ∈ A → (r.micro i b).peak * W i ≤ d i b

def signal (i) (X : r.poses A i) (j : Sigil) :
    Room f p (S.chassis.brocade R r.x (r.lens i).layer ⊤ j) :=
  if h : j.1.slot ∈ A.slots then
    chip f (r.x j.1) ((⊤ : Reserve).bits j.1)
      (X.songs (r.s i) j.1 h ((r.lens i).layer j)) ((r.s i).score j.1) (d i j.1)
  else 0

abbrev Vault (i) := Room f p (r.lab R ⊤ A i)

def rectangle (i) (X : r.poses A i) : Vault f r A i :=
  batch (reg f) (signal f r A d i X) (r.word A i)

lemma signal_bound (i X j) : IsScalarBound 0 (signal f r A d i X j) := by
  unfold signal
  split
  · exact chip_bound ..
  · exact .refl _

lemma rectangle_bound (i X) : IsScalarBound 0 (rectangle f r A d i X) :=
  batch_bound _ _ (signal_bound f r A d i X) _

abbrev Menu := (Σ i, r.poses A i) → ℝ
abbrev ArrayOf := ∀ i, Finset (r.poses A i)

variable (b c : Menu r A) (u : ℝ) (a : ArrayOf r A) (i : I)

def offer : Vault f r A i :=
  choosePile 0 (a i) (rectangle f r A d i) fun x => b ⟨i,x⟩

lemma offer_bound : IsScalarBound 0 (offer f r A d b a i) :=
  choosePile_bound _ (rectangle_bound f r A d i) ..

abbrev unit := r.unit (f.gears S.chassis) A

def length (e : (B.prime p).Eval) :=
  gap ((B.prime p).sections.rep (offer f r A d b a i) e) 0 / unit f r A i

def excess (e : (B.prime p).Eval) :=
  gap (shift ((B.prime p).sections.rep (offer f r A d b a i) e) (-u))
    ((B.prime p).sections.rep (offer f r A d c a i) e) / unit f r A i

/-- Length with price and sample local to a single microscopic index.
Applying to the corresponding restrictions is definitionally `length`. -/
def localLength (i : I) (b : r.poses A i → ℝ) (a : Finset (r.poses A i))
    (e : (B.prime p).Eval) :=
  gap ((B.prime p).sections.rep (choosePile 0 a (rectangle f r A d i) b) e) 0 /
    unit f r A i

lemma mean_length :
    ∫ e, length f r A d b a i e ∂(B.prime p).law =
      gap (offer f r A d b a i) 0 / unit f r A i := by
  unfold length
  rw [integral_div]
  congr 1
  simpa only [LMS.Sections.rep_zero_exact] using
    ((B.prime p).sections.avg_gap (offer f r A d b a i) 0).2

variable [Complete B.R]

lemma offer_good : (B.prime p).sections.Good (offer f r A d b a i) :=
  (B.prime p).allBounded (offer_bound ..)

lemma rep_offer (e) :
    (B.prime p).sections.rep (offer f r A d b a i) e =
    choosePile 0 (a i)
      (fun x => (B.prime p).sections.rep (rectangle f r A d i x) e)
      (fun x => b ⟨i,x⟩) :=
  rep_choosePile _ (B.prime p).allBounded _ (rectangle_bound f r A d i) ..

lemma length_continuous : Continuous (length f r A d b a i) := by
  unfold length
  apply Continuous.div_const
  let s := (B.prime p).sections
  simpa only [LMS.Sections.rep_zero_exact] using
    s.continuous_gap (offer_good f r A d b a i) (s.good_zero _)

lemma length_boxed : Boxed (length f r A d b a i) := by
  have h := isCompact_range (length_continuous f r A d b a i)
  obtain ⟨_,lo⟩ := h.bddBelow
  obtain ⟨_,hi⟩ := h.bddAbove
  exact ⟨_,_,fun e => ⟨lo ⟨_,rfl⟩, hi ⟨_,rfl⟩⟩⟩

lemma excess_eq {u} (hu : 0 ≤ u) (a) (i) (e) :
    excess f r A d b c u a i e =
      length f r A d (fun x => max (c x) (b x - u)) a i e - length f r A d c a i e := by
  rw [excess, length, length, rep_offer, rep_offer, rep_offer, excess_mix _ _ _ _ _ hu, sub_div]
  simp_rw [max_comm (c _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
