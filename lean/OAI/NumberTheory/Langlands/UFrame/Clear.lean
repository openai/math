module

public import OAI.NumberTheory.Langlands.UFrame.Jar
import OAI.NumberTheory.Langlands.UFrame.Fraction
import OAI.NumberTheory.Langlands.ULPlan.Tests
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Wires.Ticks
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Clearing through denominators

In the CI case, make one raw change of coordinates work for all widths
by diagonalizing on countably many cell tests. Otherwise an actual
representative exists by countable completeness.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open Depths Filter
open scoped Ac Topology

variable [Serre.Available.{0}] [DepthStepping.{0,0}]
variable {I : Type} (U : UFrame I) (P : I → Cloud)

local notation "WW" => U.jarW P
local notation "J" => U.jar P

public theorem clear_cells [U.CI] (X Y : U.Spool P) (f : (WW).Mat X Y)
    {pairs : I → Type*}
    (a : ∀ i, pairs i → (P i).W.Mat (U.pass P i X) (U.pass P i X))
    (b : ∀ i, pairs i → (P i).W.Mat (U.pass P i X) (U.pass P i Y))
    (one : ∀ n : ℕ, ∃ x : ∀ i, pairs i,
      ((WW).coeff (U.jarMat P X X fun i => a i (x i)) n).IsIso ∧
      (WW).coeff (U.jarMat P X X (fun i => a i (x i)) ≫ₐ f) n =
        (WW).coeff (U.jarMat P X Y (fun i => b i (x i))) n) :
    ∃ x : ∀ i, pairs i,
      (U.jarMat P X X fun i => a i (x i)).IsIso ∧
      U.jarMat P X X (fun i => a i (x i)) ≫ₐ f = U.jarMat P X Y (fun i => b i (x i)) := by
  let A := fun x : ∀ i, pairs i => U.jarMat P X X fun i => a i (x i)
  let B := fun x : ∀ i, pairs i => U.jarMat P X Y fun i => b i (x i)
  let p (n : ℕ) (x : ∀ i, pairs i) :=
    ((WW).coeff (A x) n).IsIso ∧ (WW).coeff (A x ≫ₐ f) n = (WW).coeff (B x) n
  have test (n : ℕ) : U.CTest (p n) := by
    apply CTest.and
    · exact (J).ctest_iso ((WW).eval n X) ((WW).eval n X) (fun i (x : pairs i) => (P i).W.coeff (a i x) n)
    · exact (J).ctest_seq ((WW).eval n X) _ _ ((WW).coeff f n)
        (fun i (x : pairs i) => (P i).W.coeff (a i x) n) (fun i (x : pairs i) => (P i).W.coeff (b i x) n)

  change ∀ n, ∃ x, p n x at one
  choose s hs using one
  have pick (n : ℕ) : ∀ᶠ k in atTop, p n (s k) := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop n] with k hk hnk
    have hpos : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have le : (n:ℝ) ≤ k := Nat.cast_le.mpr hnk
    refine ⟨(WW).coeff_isIso ((WW).isIso_of_coeff _ hpos (hs k).1) _, ?_⟩
    rw [← (WW).res_coeff le, ← (WW).res_coeff le (B (s k)), (hs k).2]
  obtain ⟨x,hx⟩ := U.ctest_diagonal _ test s pick
  exact ⟨x,(WW).isIso_of_coeff _ (Nat.cast_pos.mpr Nat.zero_lt_one) (hx 1).1,
    (WW).coeff_ext_nat fun n => (hx n).2⟩

/-- With supplied periods, we can clear with some member of that family at
each component. Negative depths here mean zero. -/
public theorem jar_periods [U.CI] (X Y : U.Spool P) (f : (WW).Mat X Y)
    (p : ∀ i, ℝ → (P i).W.Mat (U.pass P i X) (U.pass P i X))
    (hp : ∀ i t d, ((P i).W.coeff (p i t) d).range = D t _) :
    ∃ (t : I → ℝ), ∃ b, (∀ i, 0 < t i) ∧
      (U.jarMat P X X fun i => p i (t i)).IsIso ∧
      U.jarMat P X X (fun i => p i (t i)) ≫ₐ f = U.jarMat P X Y b := by
  obtain ⟨g,hg⟩ := CI.exists_tendsto U
  obtain ⟨s,hs,hpos⟩ : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ ∀ i, 0 < s i := by
    obtain ⟨s,_,hpos,hs⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    exact ⟨s,hs,hpos⟩
  obtain ⟨x,hx⟩ := U.clear_cells P X Y f
    (pairs := fun i => {t : ℝ // 0 < t} × (P i).W.Mat (U.pass P i X) (U.pass P i Y))
    (fun i x => p i x.1) (fun _ x => x.2) (fun n =>
      let ⟨t,b,ht,h⟩ := U.jar_paid_width P X Y ((WW).coeff f n) p
        (fun i t => hp i t n) _ (hs.comp hg)
      ⟨fun i => (⟨t i,(hpos (g i)).trans_le (ht i)⟩,b i), h⟩)
  exact ⟨_,_,fun i => (x i).1.prop, hx⟩

theorem jar_fraction_nonci (hn : ¬ U.CI)
    (X Y : U.Spool P) (f : (WW).Mat X Y) :
    ∃ b, U.jarMat P X Y b = f := by
  have hf : ∀ i, ((J).weight i).Faithful := by
    intro i
    rw [jar_weight]
    exact (len_faithful _).en
  choose g hg using fun n : ℕ =>
    (J).map_nonci _ _ hn hf ((WW).coeff f n)
  have inc (n : ℕ) : (n:ℝ) ≤ ↑(n+1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ n)
  have ok (n : ℕ) : ∀ᶠ i in U.f, (P i).W.res (inc n)
      (X := U.pass P i X) (Y := U.pass P i Y) (g (n+1) i) = g n i := by
    have e := (WW).coeff_down f (inc n)
    rw [← hg, ← hg, jarW_down, jarW_down, ← ULPlan.map_seq, ← ULPlan.map_seq] at e
    exact ((J).map_eq_nonci _ _ hn hf e).mono fun i hi =>
      ((P i).W.res_eq_iff ..).mpr hi
  have raw : ∀ᶠ i in U.f, ∃ b : (P i).W.Mat (U.pass P i X) (U.pass P i Y),
      ∀ n : ℕ, (P i).W.coeff b n = g n i := by
    filter_upwards [U.eventually_omega_of_not_ci hn ok] with i hi
    exact (P i).W.of_tower _ inc (fun t => let ⟨n,h⟩ := exists_nat_gt t; ⟨n,h.le⟩) _ hi
  obtain ⟨b,hb⟩ := U.eventually_exists.mp raw
  refine ⟨b, (WW).coeff_ext_nat fun n => ?_⟩
  rw [coeff_jarMat, ← hg]
  exact (J).map_congr_ae _ _ (hb.mono fun i hi => hi n)

public theorem jar_fraction (X Y : U.Spool P) (f : (WW).Mat X Y) :
    ∃ a b, (U.jarMat P X X a).IsIso ∧ U.jarMat P X X a ≫ₐ f = U.jarMat P X Y b := by
  by_cases h : U.CI
  · choose p hp using fun i => (P i).W.exists_period (U.pass P i X)
    obtain ⟨_,_,_,k⟩ := U.jar_periods P X Y f p (fun i t d => (hp i t).range d)
    exact ⟨_,_,k⟩
  · obtain ⟨a,ha⟩ := U.jar_fraction_nonci P h X X (aid _)
    obtain ⟨b,hb⟩ := U.jar_fraction_nonci P h X Y f
    refine ⟨a,b, ?_⟩
    rw [ha,hb,Mor.aid_seq]
    exact ⟨(IsoA.refl _).hom_isIso,rfl⟩

end OAI.NumberTheory.Langlands.UFrame
