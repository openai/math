module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Runout
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Trellis

/-!
# A common hall and grids on an oscillator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Plinth Station
open scoped Classical Finset

variable {k : ℕ} {N : Plinth r.v k} {a : Badge} {A : Badges} {v : Viewport U}

/-- Grid spacing for ratio c. -/
abbrev teeth (r : Station I l y) (a : Badge) (c : ℝ) (i) := GoodTeeth.amount r a c i

def crowd (r : Station I l y) (a : Badge) (c : ℝ) (i : I) : ℝ :=
  ∏ j, (teeth r a c i j : ℝ)

namespace Tempo
variable (w : Tempo r U N A a) {c d : ℝ}
include w

lemma teeth_limit (hc : 0 ≤ c) (j) :
    Tendsto (fun i => teeth r a c i j / stride r a i j) U.f (𝓝 c) := by
  have h := (w.stride_top j).inv_tendsto_atTop.const_add c
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall (fun i => (le_div_iff₀ (w.stride_pos ..)).mpr (Nat.le_ceil _))) (.of_forall ?_)
  intro i
  have p := w.stride_pos i j
  rw [div_le_iff₀ p, add_mul, Pi.inv_apply, inv_mul_cancel₀ p.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg hc p.le)).le

lemma crowd_limit (hc : 0 ≤ c) :
    Tendsto (fun i => stake r a i * crowd r a c i / r.sideMass i a)
      U.f (𝓝 (c ^ Fintype.card S.clock.Osc)) := by
  have h : Tendsto (fun i => ∏ j, teeth r a c i j / stride r a i j) U.f
      (𝓝 (c ^ Fintype.card S.clock.Osc)) := by
    simpa using tendsto_finsetProd Finset.univ (fun j _ => w.teeth_limit hc j)
  refine h.congr fun i => ?_
  rw [Finset.prod_div_distrib, stake, crowd]
  field_simp [(r.sideMass_pos i a).ne']

lemma teeth_mono (h : c ≤ d) (i) : teeth r a c i ≤ teeth r a d i :=
  fun j => Nat.ceil_mono (mul_le_mul_of_nonneg_right h (w.stride_pos i j).le)

lemma teeth_pos (h : 0 < c) (i j) : 0 < teeth r a c i j :=
  Nat.ceil_pos.mpr (mul_pos h (w.stride_pos ..))

lemma crowd_pos (h : 0 < c) (i) : 0 < crowd r a c i :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (w.teeth_pos h ..)

end Tempo

/-- The kiosk packaged with its fields. -/
structure Hall (N : Plinth r.v k) (v : Viewport U) (z : S.clock.Osc → ℝ) where
  actors : Badges
  lead : Badge
  grille : N.Grille
  stand : Kiosk U actors lead grille v.width z
  tier : ℕ
  low : ∀ᶠ i in U.f, ∀ j n, (stand.pass i j n).Tier tier

namespace Hall

variable {z : S.clock.Osc → ℝ} (h : Hall N v z)

abbrev Arch (i) := h.stand.Arch i
abbrev Seat (i) := Glass.Seat S.clock.Osc (h.Arch i)
abbrev Crowd (i) := Trellis S.clock.Osc (h.Arch i)
abbrev Branch (a) (i) := Fin (r.mixes i h.lead a)
abbrev branch (a) (i) : h.Arch i → h.Branch a i := h.stand.net.branch i a
abbrev pass (i) (s : h.Seat i) := h.stand.pass i s.1 s.2

def aisle (a) (i) (b : h.Branch a i) : Finset (h.Arch i) :=
  {j | h.branch a i j = b}

lemma branch_ne (a i) : Nonempty (h.Branch a i) :=
  Fin.pos_iff_nonempty.mp (r.mixes_pos ..)

lemma aisle_lead (i) (b : h.Branch h.lead i) :
    h.aisle h.lead i b = Finset.univ := by
  have : Subsingleton (h.Branch h.lead i) := by
    unfold Branch
    rw [mixes_self]
    infer_instance
  ext
  simp [aisle, Subsingleton.elim (h.branch _ _ _) b]

def openSeat (i) (s : h.Seat i) := h.stand.net.label i s.1 ∈ N.addresses i

lemma real (i) (s : h.Seat i) (ok : h.openSeat i s) : (h.pass i s).real := by
  unfold Pass.real pass
  rw [h.stand.lab]
  exact ok

lemma roomy (ha : a ∈ h.actors.atSlot k) (b : ∀ i, h.Branch a i) :
    Tendsto (fun i => #(h.aisle a i (b i)) * r.sideMass i a) U.f (𝓝 N.area) := by

  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.stand.net.counts a ha (ε/2) (half_pos he)] with i hi
  rw [Real.dist_eq]
  exact (hi (b i)).1.trans_lt (half_lt_self he)

def vacant (a) (i) (b : h.Branch a i) : Finset (h.Arch i) :=
  {j | h.branch a i j = b ∧ h.stand.net.label i j ∉ N.addresses i}

lemma missed (ha : a ∈ h.actors.atSlot k) (b : ∀ i, h.Branch a i) :
    Tendsto (fun i => #(h.vacant a i (b i)) * r.sideMass i a) U.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.stand.net.counts a ha (ε/2) (half_pos he)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (r.sideMass_pos _ _).le)]
  exact (hi (b i)).2.trans_lt (half_lt_self he)

end Hall

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
