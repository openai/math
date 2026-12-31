module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Fold
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Receipt
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Physical recipe for year samplers

On a pose taking one string pair at each required slot (and possibly more),
make the finite-duration experiments **literally**. This uses the arithmetic
local system of the Festival; define the resulting lattice, shift it to make
the prefix, read at this evaluation, return that subobject in the window.

The identification with a window predicate is only intended on-spec
(nonnegative durations, width and price bound respected).
See `cash_inscription`; and see the separate playback results on the pose tiers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open Duration

section

variable {ι : Type} [DecidableEq ι] {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
  (J : SGFun K.groupoid (Row.core C))
  {S : LMS C} {κ : ι → Lab K} (x y : ∀ i, S (J.row (κ i)))

lemma fold_mono {a : Finset ι} (t : Duration.Tree a) (h : ∀ i ∈ a, x i ≤ y i) :
    fold J x t ≤ fold J y t := by
  induction t with
  | nil => rw [fold, fold]
  | single i =>
    rw [fold, fold]
    exact S.act_mono _ (h i (Finset.mem_singleton_self _))
  | cat c _ _ ih jh =>
    rw [fold, fold]
    exact S.act_mono _ (S.act_mono _ (S.mul_mono (ih fun i hi => h i (c.left hi))
      (jh fun i hi => h i (c.right hi))))

lemma fold_zero {a : Finset ι} (t : Duration.Tree a) :
    fold J (S := S) (κ := κ) (fun _ => 0) t = 0 := by
  induction t with
  | nil => rw [fold]
  | single i => rw [fold, S.act_zero]
  | cat _ _ _ ih jh => rw [fold, ih, jh, S.mul_zero_zero, S.act_zero, S.act_zero]

lemma batch_congr (a) (h : ∀ i ∈ a, x i = y i) : batch J x a = batch J y a :=
  le_antisymm (fold_mono _ _ _ _ (fun i hi => (h i hi).le))
    (fold_mono _ _ _ _ (fun i hi => (h i hi).ge))

lemma batch_nonpos (a) (h : ∀ i ∈ a, x i ≤ 0) : batch J x a ≤ 0 :=
  le_trans (fold_mono _ _ (fun _ => 0) _ h) (fold_zero ..).le

end

open Supply ArithmeticIntersections Arith

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable [LengthComplete B.R.G]
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}

section
variable (f : Festival B T R)
variable (t : Terrain l y) (w : Sigils) (P : t.venue.Pose Z) (d : Badge → ℝ)

def tap (j : Sigil) :
    Room f p (S.chassis.brocade R Badge.chip (fun j => zoomMicro j.2) ⊤ j) :=
  if h : j.1.slot ∈ Z then
    Duration.chip f j.1.chip ((⊤ : Reserve).bits j.1)
      (P.songs t.sched j.1 h (zoomMicro j.2)) (t.sched.score j.1) (d j.1)
  else 0

def plate : Room f p (address S R w) :=
  batch (reg f) (tap f t P d) w

/-- Finite-duration offer in the local arithmetic system.
Tensor first on the individual pose; then shift to price h above the base and
take join with the base. -/
def printout (h : ℝ) : Room f p (address S R w) :=
  packet 0 (plate f t w P d) h

lemma plate_bound : IsScalarBound 0 (plate f t w P d) := by
  refine batch_bound _ _ (fun j => ?_) _
  unfold tap
  split
  · exact chip_bound ..
  · exact .refl _

lemma printout_bound (h : ℝ) : IsScalarBound 0 (printout f t w P d h) :=
  ((plate_bound f t w P d).shift h).sup (.refl _)

lemma plate_nonpos (hd : ∀ b ∈ w.forget, 0 ≤ d b) :
    plate f t w P d ≤ 0 := by
  apply batch_nonpos
  intro j hj
  have h := hd _ (Finset.mem_image_of_mem Prod.fst hj)
  unfold tap
  split
  · apply batch_nonpos
    intro k _
    exact clip_le _ _ (mul_nonneg (Micro.M_pos _).le h)
  · exact le_rfl

lemma plate_restrict {Z'} (h : Z' ⊆ Z) (hs : ∀ i ∈ w, i.1.slot ∈ Z') :
    plate f t w (P.restrict h) d = plate f t w P d := by
  apply batch_congr
  intro i hi
  rw [tap, tap, dite_eq_left (hs i hi), dite_eq_left (h (hs i hi))]
  rfl
end

variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
  [(B.prime p).Central]
variable (f : Festival B T R) (e : EncoreSeat (B.prime p))

abbrev row (S : FieldSetup F) (w : Sigils) :=
  singRow f e (address S R w)

/-- Our sampler with its literal finite-duration offers. -/
def inscription (l : S.Scope p) (y : ℕ → S.QuakeShape) : Sampler (vox f e) l y where
  sample t w _ P d Ω h := purse Ω (read f e (printout f t w P d h))

variable [Complete B.R]
variable (t : Terrain l y) (w : Sigils) (P : t.venue.Pose Z) (d : Badge → ℝ)

section
omit [GenericKit] [VelocityKit] [B.R.SlopeTensor] [B.R.NeutralTensor] [(B.prime p).Central]

lemma printout_good (h : ℝ) : (B.prime p).sections.Good (printout f t w P d h) :=
  (B.prime p).allBounded (printout_bound ..)

lemma plate_good : (B.prime p).sections.Good (plate f t w P d) :=
  (B.prime p).allBounded (plate_bound ..)

end

omit [VelocityKit] [B.R.NeutralTensor] in
lemma read_plate_nonpos (hd : ∀ b ∈ w.forget, 0 ≤ d b) :
    read f e (plate f t w P d) ≤ 0 := by
  have r := (plate_good f t w P d).le ((B.prime p).sections.good_zero _)
    (plate_nonpos f t w P d hd) e.s.e
  simpa only [Duration.read, LMS.Sections.rep_zero_exact, LMS.Embedding.map_zero]
    using! e.s.emb.map_le_map.mpr r

omit [VelocityKit] [B.R.NeutralTensor] in
lemma read_printout (h : ℝ) :
    read f e (printout f t w P d h) = packet 0 (read f e (plate f t w P d)) h := by
  have g := plate_good f t w P d
  rw [Duration.read, printout, packet, (g.shift h).rep_sup ((B.prime p).sections.good_zero _),
    g.rep_shift, LMS.Sections.rep_zero_exact, LMS.Embedding.map_sup, LMS.Embedding.map_shift,
    LMS.Embedding.map_zero]
  rfl

/-- The sample is **exactly** the price offer read at this evaluation;
the cash map implements prefix coordinates at the bottom. -/
theorem cash_inscription (hd : ∀ b ∈ w.forget, 0 ≤ d b)
    {Ω h : ℝ} (hn : 0 ≤ Ω) (hw : h ≤ Ω) :
    cash (row f e S w) ((inscription f e l y).sample t w P d Ω h) =
      read f e (printout f t w P d h) := by
  change cash _ (purse Ω _) = _
  rw [read_printout]
  refine cash_purse le_sup_right (sup_le ?_ (le_shift _ hn)) hn
  exact (shift_mono_left _ (read_plate_nonpos f e t w P d hd)).trans (shift_mono_right _ hw)

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
