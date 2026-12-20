module

public import OAI.NumberTheory.ShaFiniteness.Seed.Stage
import OAI.NumberTheory.ShaFiniteness.Seed.Sparse
import OAI.NumberTheory.ShaFiniteness.Green.Height
import OAI.NumberTheory.ShaFiniteness.Twist.Grid
import OAI.NumberTheory.ShaFiniteness.Twist.Basic

/-!
# The switch construction

For two prescribed reductions the allowed section cost is much
tighter. Use the sparse construction (quadratic cost), then the
moving lemma.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

@[money_unfold] def pairCount (u : Param) : ℕ :=
  8 * block u 29960

@[money_unfold] def sparseCount (u : Param) : ℕ :=
  512 * block u 29920

variable {E : Geo} {S : Finset Nat.Primes} {u : Param} {p q : Nat.Primes}
  {M : ℕ} {T : Twist E} {c : ℝ} {U : Pt}
  {K : Amb} [NumberField K]

private lemma gap (h : Game E S u p M T c q U) (ha : U ∈ Algebraic E) (g : AutC) :
    height E (U - T.twist g U) ≤ 4 := by
  have : NeZero M := ⟨(p.property.pos.trans_le h.ple).ne'⟩
  have ht : height E (T.twist g U) = height E U := by
    rw [Twist.twist, height_add_grid ((auto_mem_algebraic g).mpr ha)
      (mem_grid.mpr (h.killed g)), height_auto g ha]
  apply (height_sub_le ha ((T.twist_mem_algebraic g).mpr ha)).trans
  have hu := h.tiny.trans (exp_le_one_iff.mpr (neg_nonpos.mpr u.P_pos.le))
  rw [ht]
  linarith only [hu]

lemma pairCount_le (u : Param) : pairCount u ≤ stageDeg u := by money

lemma pairCount_ratio (u : Param) :
    (pairCount u : ℝ) / stageDeg u = (u.X ^ 40)⁻¹ := by money

variable {ι : Type} [Fintype ι] {t : ι → Pt}

private lemma pair_start (h : Game E S u p M T c q U) (r : Ready S u p T U K)
    (hi : Function.Injective t) (ht : ∀ i, t i ∈ grid u.D) (hc : Fintype.card ι ≤ 2) :
    ∃ f, Tight E K (pins (p := p) T U 1 t) (pairCount u) (firstDeg u)
      (1e5 * firstDeg u * u.X ^ 20) f ∧ f ≠ 0 := by
  have marks := marks_pins r.defined 1 (good_not_dvd_D h.pgood u) r.grid hi ht
  refine sparse h.pgood marks ((pairCount_le u).trans h.stageDeg_le)
    h.cheap (by money only) (sparseCount u) ?_ ?_
  · grw [hc]
    money only
  · grw [h.high, r.cost, r.deg, h.csmall]
    money (mode := 1) (budget := 500000) only

lemma pair_span (h : Game E S u p M T c q U) (r : Ready S u p T U K)
    (r' : ∀ g, Ready S u p T U (joinConj K g))
    (hi : Function.Injective t) (ht : ∀ i, t i ∈ grid u.D) (hc : Fintype.card ι ≤ 2) :
    ∃ g, TightSpan E (joinConj K g) (pins (p := p) T U 1 t) (pairCount u) (stageDeg u)
      (1e6 * stageDeg u * u.X ^ 20) := by
  obtain ⟨f,hf,hne⟩ := pair_start h r hi ht hc
  let W : ℝ := 1e3 * firstDeg u
  have hd : 2 ≤ firstDeg u := by money only
  have step := span_moved h.cheap r.defined hf hne h.hard (gridField E u.D)
    (fun i => grid_defined E u.D (ht i))
    (by grw [finrank_gridField_le]; money only)
    S h.good (W := W) (by dsimp [W]; positivity)
    (fun g => by
      grw [(r' g).cost, gap h r.defined.algebraic g, h.logs]
      money only)
    hd (6 * firstDeg u) (by omega)
  rw [show 2 * firstDeg u + 6 * firstDeg u = stageDeg u by unfold stageDeg; omega] at step
  obtain ⟨g,hg⟩ := step
  refine ⟨g,hg.mono ?_⟩
  grw [h.csmall]
  money only

lemma Game.pair [Pads] (h : Game E S u p M T c q U) (r : Ready S u p T U K)
    (r' : ∀ g, Ready S u p T U (joinConj K g))
    (τ : Pt) (hτ : τ ∈ grid u.D) :
    ∃ (L : Amb) (_ : NumberField L) (P : Pt),
      Fine E S u p T L P ∧
      height E P ≤ u.X ^ 20 * √u.X ∧
      Often L (u.X ^ 40)⁻¹ (fun e : Pad p => E.rho (.fin e) (P - T.ctr e) < 1) ∧
      Often L (u.X ^ 40)⁻¹ (fun e : Pad p => E.rho (.fin e) (P - T.ctr e - τ) < 1) := by
  classical
  let A : Finset Pt := {0, τ}
  have ht (i : A) : i.val ∈ grid u.D := by
    rcases i with ⟨x,hx⟩
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (grid u.D).zero_mem
    · exact hτ
  have hc : Fintype.card A ≤ 2 := by
    rw [Fintype.card_coe]
    exact (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨g,hg⟩ := pair_span h r r' Subtype.val_injective ht hc
  obtain ⟨L,_,P,hf,hh,ho⟩ := h.stage (r' g) (n := 1) u.D_pos
    (fun s _ => s.property.not_dvd_one)
    Subtype.val_injective ht (pairCount_le u)
    (by grw [hc]; money only)
    (by money only) (by money only) hg
  simp only [pairCount_ratio,one_smul] at ho
  refine ⟨L,inferInstance,P,hf,hh.trans ?_,?_,ho ⟨τ,by simp [A]⟩⟩
  · money only
  · simpa only [sub_zero] using ho ⟨0,by simp [A]⟩

end Seed
end OAI.NumberTheory.ShaFiniteness
