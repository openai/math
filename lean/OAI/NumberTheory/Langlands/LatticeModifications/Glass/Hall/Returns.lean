module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day.Interest
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Spotlight

/-!
# Returning a slot share
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open scoped Classical
open Chorale Role Crystal

variable {v : Viewport U} {d : Day Z (Ax S)}
  {k : ℕ} {N : Plinth r.v k} {a : Badge}
  {z : Dance S} {h : Hall N v z}

/-- Slot share of a reference seat target in units of the active purse.
Depends also on which of the two packet Turns, via `fraction`. -/
def share (h : Hall N v z) (t : d.Turn) (a : Badge) (i) :=
  t.fraction * stake r h.lead i / stake r a i

def options (h : Hall N v z) (a : Badge) (i : I) : ℝ := r.mixes i h.lead a

lemma options_pos (h : Hall N v z) (a) (i) : 0 < h.options a i :=
  Nat.cast_pos.mpr (r.mixes_pos ..)

lemma options_card (h : Hall N v z) (a) (i) :
    (Fintype.card (h.Branch a i) : ℝ) = h.options a i := by
  simp [options, Branch]

lemma Admits.stake_pos (ad : h.Admits a) (i) : 0 < stake r a i := by
  obtain ⟨_, pace⟩ := ad.rate
  exact pace.stake_pos i

lemma Admits.crowd_pos (ad : h.Admits a) {c} (hc : 0 < c) (i) :
    0 < crowd r a c i := by
  obtain ⟨_, pace⟩ := ad.rate
  exact pace.crowd_pos hc i

lemma share_pos (lead : h.Admits h.lead) (ad : h.Admits a) (t : d.Turn) (i) :
    0 < h.share t a i :=
  div_pos (mul_pos t.frac_pos (lead.stake_pos i)) (ad.stake_pos i)

private lemma combine (n x y u v s t e f : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hy : 0 < y) (ht : 0 < t) :
    (n*u/v * (x*s/u * (e*f))) / (y*t/v) =
      n * (s/t) * (e*x/y * f) := by
  field_simp

/-- Each slot has branch options; their multiple of the reference share,
tilted by levy and the ratio of grid sizes, tends to one.
Used both for calibration with a minimizing gap, and for
hunting disjoint trellises. -/
lemma returns (lead : h.Admits h.lead) (ad : h.Admits a)
    (t : d.Turn) {g} (hg : 0 < g) :
    Tendsto (fun i =>
        h.options a i *
          (crowd r h.lead d.reference i / crowd r a (t.ratio g) i) *
          (h.share t a i * Singer.levy (Fintype.card (Ax S)) g))
      U.f (𝓝 1) := by
  obtain ⟨_, lead⟩ := lead.rate
  obtain ⟨_, pace⟩ := ad.rate
  let tilt := t.fraction * Singer.levy (Fintype.card (Ax S)) g
  have lim := ((h.stand.net.ratio _ ad.spot).mul
    ((lead.crowd_limit d.ref_pos.le).mul_const tilt)).div
    (pace.crowd_limit (t.ratio_pos hg).le) (pow_pos (t.ratio_pos hg) _).ne'
  dsimp only [tilt] at lim
  rw [one_mul, ← t.tilt, div_self (pow_pos (t.ratio_pos hg) _).ne'] at lim
  refine lim.congr' (Eventually.of_forall fun i => ?_)
  exact combine _ _ _ _ _ _ _ _ _ (r.sideMass_pos ..) (r.sideMass_pos ..)
    (ad.stake_pos i) (ad.crowd_pos (t.ratio_pos hg) i)

private lemma spend_aux (n s t x l b : ℝ)
    (ht : 0 < t)
    (h : 1 ≤ b * (n * (s/t) * (x*l))) :
    t ≤ n * ((b*x)*(s*l)) := by
  calc
    t ≤ (b * (n * (s/t) * (x*l)))*t := le_mul_of_one_le_left ht.le h
    _ = n*((b*x)*(s*l)) := by field_simp

lemma spend (lead : h.Admits h.lead) (ad : h.Admits a)
    (t : d.Turn) {g} (hg : 0 < g) :
    ∀ᶠ i in U.f,
      crowd r a (t.ratio g) i ≤ h.options a i *
        ((d.α * h.share t a i) *
          (crowd r h.lead d.reference i * Singer.levy (Fintype.card (Ax S)) g)) := by
  have lim := (returns lead ad t hg).const_mul d.α
  rw [mul_one] at lim
  filter_upwards [lim.eventually (lt_mem_nhds d.expand)] with i hi
  exact spend_aux _ _ _ _ _ _ (ad.crowd_pos (t.ratio_pos hg) i) hi.le

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall
