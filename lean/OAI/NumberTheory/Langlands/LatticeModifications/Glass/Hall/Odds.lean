module

import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall.Returns

/-!
# Subtrellis lottery odds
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

private lemma stride_slow (lead : h.Admits h.lead) (ad : h.Admits a)
    (vary : a ≠ h.lead) (j) :
    Tendsto (fun i => stride r a i j / stride r h.lead i j) U.f (𝓝 0) := by
  obtain ⟨_, lx⟩ := lead.rate
  obtain ⟨_, ay⟩ := ad.rate
  have small := (h.stand.fast.2 a ad.spot vary).speed
    (lx.flight.big _ lx.mem) (ay.flight.big _ ay.mem)
  simpa [stride, mul_div_mul_comm] using
    small.mul_const (r.walk a j / r.walk h.lead j)

def load (h : Hall N v z) (d : Day Z (Ax S)) (a : Badge) (c : ℝ) (i : I) (j : Ax S) : ℝ :=
  teeth r h.lead d.reference i j / (teeth r a c i j : ℝ)

variable {c : ℝ}

private lemma simplify {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (x/a)/(y/b)*(a/b) = (y/x)⁻¹ := by field_simp

lemma load_top (lead : h.Admits h.lead) (ad : h.Admits a)
    (vary : a ≠ h.lead) (hc : 0 < c) (d : Day Z (Ax S)) (j) :
    Tendsto (fun i => h.load d a c i j) U.f atTop := by
  obtain ⟨_, lx⟩ := lead.rate
  obtain ⟨_, ay⟩ := ad.rate
  suffices small : Tendsto (fun i => (h.load d a c i j)⁻¹) U.f (𝓝[>] 0) by
    simpa [Pi.inv_def] using small.inv_tendsto_nhdsGT_zero
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have l := ((ay.teeth_limit hc.le j).div
      (lx.teeth_limit d.ref_pos.le j) d.ref_pos.ne').mul (stride_slow lead ad vary j)
    rw [mul_zero] at l
    exact l.congr' (Eventually.of_forall fun i =>
      simplify (ay.stride_pos i j) (lx.stride_pos i j))
  · refine Eventually.of_forall fun i => ?_
    rw [Set.mem_Ioi, inv_pos, load]
    exact div_pos (Nat.cast_pos.mpr (lx.teeth_pos d.ref_pos ..))
        (Nat.cast_pos.mpr (ay.teeth_pos hc ..))

def blocks (h : Hall N v z) (d : Day Z (Ax S)) (a : Badge) (c : ℝ) (i j) :=
  ⌊h.load d a c i j⌋₊

def odds (h : Hall N v z) (d : Day Z (Ax S)) (a : Badge) (c : ℝ) (i) :=
  h.options a i * ∏ j, (h.blocks d a c i j : ℝ)

lemma blocks_pos (lead : h.Admits h.lead) (ad : h.Admits a)
    (vary : a ≠ h.lead) (hc : 0 < c) (d : Day Z (Ax S)) :
    ∀ᶠ i in U.f, ∀ j, 0 < h.blocks d a c i j :=
  eventually_all.mpr fun j =>
    (tendsto_nat_floor_atTop.comp (load_top lead ad vary hc d j)).eventually
      (eventually_gt_atTop 0)

lemma fits (ad : h.Admits a) (hc : 0 < c) (d : Day Z (Ax S)) (i j) :
    h.blocks d a c i j * teeth r a c i j ≤ teeth r h.lead d.reference i j := by
  obtain ⟨_, pace⟩ := ad.rate
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (pace.teeth_pos hc ..))).mp
    (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

private lemma normalized_blocks (lead : h.Admits h.lead) (ad : h.Admits a)
    (vary : a ≠ h.lead) (hc : 0 < c) (d : Day Z (Ax S)) :
    Tendsto (fun i => (∏ j, (h.blocks d a c i j : ℝ)) /
        (crowd r h.lead d.reference i / crowd r a c i)) U.f (𝓝 1) := by
  have l (j) :
      Tendsto (fun i => h.blocks d a c i j / h.load d a c i j) U.f (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (load_top lead ad vary hc d j)
  simpa [load, crowd, Finset.prod_div_distrib] using
    tendsto_finsetProd Finset.univ (fun j _ => l j)

private lemma weight {o b x y s l : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (o*(x/y)*(s*l)) * (b/(x/y)) = (o*b)*s*l := by field_simp

lemma odds_limit (lead : h.Admits h.lead) (ad : h.Admits a)
    (vary : a ≠ h.lead) (t : d.Turn) {g} (hg : 0 < g) :
    Tendsto (fun i =>
      h.odds d a (t.ratio g) i * h.share t a i * Singer.levy (Fintype.card (Ax S)) g)
      U.f (𝓝 1) := by
  have l := (returns lead ad t hg).mul
    (normalized_blocks lead ad vary (t.ratio_pos hg) d)
  rw [one_mul] at l
  exact l.congr' (Eventually.of_forall fun i =>
    weight (lead.crowd_pos d.ref_pos i) (ad.crowd_pos (t.ratio_pos hg) i))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall
