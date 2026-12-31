module

public import OAI.NumberTheory.Langlands.Degree.Potential
public import OAI.NumberTheory.Langlands.Degree.EnergyAPI
public import OAI.NumberTheory.Langlands.FlagSlice
public import OAI.NumberTheory.Langlands.Degree.HN2
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs

/-!
# Grid-slope interface

Proximal calculus for a supermodular degree of finite energy (L² HN).
In particular the ascending slope squared at a finite score is exactly
the grid energy on its cuts. This is the intrinsic slope form of the
regularity test in Paper 9 S7.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped NNReal ENNReal
open Set

namespace FlagChain

variable {L : Type*} [CompleteLattice L] {n : ℕ} (C : FlagChain L n)

/-- Chain extracted from the cuts of a score. -/
def Samples (F : Score L) : Prop :=
  ∀ k, C.cut k = ⊥ ∨ C.cut k = ⊤ ∨ C.cut k ∈ range F.ge ∨ C.cut k ∈ range F.gt

theorem Samples.aligned {F : Score L} (h : C.Samples F) : C.Aligned F := by
  intro k t
  rcases h k with e | e | ⟨u,e⟩ | ⟨u,e⟩
  · exact .inl (e.le.trans bot_le)
  · exact .inr (le_top.trans e.ge)
  · rw [← e]
    exact (le_total ..).imp (fun h => F.ge_antitone h) (fun h => F.ge_antitone h)
  · rw [← e]
    exact (le_or_gt ..).imp (fun h => (F.gt_le_ge u).trans (F.ge_antitone h)) F.ge_le_gt

end FlagChain

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (D : Degree L) {n : ℕ} (C : FlagChain L n)

/-- Residual energy at a scored grid, for a degree already including any tilts.
Finite endpoints assumed. -/
def residual (s : Fin n → ℝ) :=
  ∑ i, (D.slice' (C.le i) + flat (-s i)).energy

/-- Lovász potential and its Moreau envelopes. -/
structure PotentialFacts : Prop where
  mem_dom (X) : X ∈ D.potential.dom ↔ D.lovasz X ≠ ⊥
  val (X) : D.potential X = (D.lovasz X).toReal
  lovasz_eq {X} (h : X ∈ D.potential.dom) : D.lovasz X = ↑(D.potential X)
  add_l2 {E : Degree L} (h : E.hn.L2) : (D+E).hn.L2
  smul_l2 (a : ℝ≥0) : (a • D).hn.L2
  plus_dom {E : Degree L} (h : E.hn.L2) :
    (D+E).potential.dom = D.potential.dom ∩ E.potential.dom
  plus_val {E : Degree L} (h : E.hn.L2) {X} (hx : X ∈ D.potential.dom ∩ E.potential.dom) :
    (D+E).potential X = D.potential X + E.potential X
  scale {a : ℝ≥0} (ha : 0 < a) :
    (a • D).potential.Same (D.potential.scale a ha)
  pair_mix {E : Degree L} (h : E.hn.L2) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    ((D.pairWith E).mix a b).Same (a • D + b • E).potential
  ind_mem (x : L) : Score2.ind x ∈ D.potential.dom ↔ D x ≠ ⊥
  ind_val (x : L) : D.potential (.ind x) = (D x).toReal
  addConst_mem (X : Score2 L) (s) : X.addConst s ∈ D.potential.dom ↔ X ∈ D.potential.dom
  addConst_val {X : Score2 L} (h : X ∈ D.potential.dom) (s) :
    D.potential (X.addConst s) = D.potential X + s * D.total
  dilate_mem (X : Score2 L) {s} (hs : 0 < s) : X.scale s ∈ D.potential.dom ↔ X ∈ D.potential.dom
  dilate_val (X : Score2 L) {s} (hs : 0 ≤ s) : D.potential (X.scale s) = s * D.potential X
  major {X : Score2 L} (h : X ∈ D.potential.dom) : D.potential X ≤ D.hn2.pair X
  hn_mem : D.hn2 ∈ D.potential.dom
  hn_val : D.potential D.hn2 = D.energy.toReal
  tilt_l2 (X : Score2 L) : (D + X.degree).hn.L2
  tilt_dom (X : Score2 L) : (D + X.degree).potential.dom = D.potential.dom
  tilt_val (X : Score2 L) {Y} (h : Y ∈ D.potential.dom) :
    (D + X.degree).potential Y = D.potential Y + X.pair Y
  prox {t : ℝ≥0} (ht : 0 < t) (X : Score2 L) :
    D.potential.prox t X = (t • D + X.degree).hn2
  moreau {t : ℝ≥0} (ht : 0 < t) (X : Score2 L) :
    2 * t * D.potential.M t X =
      (t • D + X.degree).energy.toReal - dist X 0 ^ 2

/-- Grading through the chain. Unless specified, for regular chain cuts. -/
structure GradingFacts : Prop where
  mem_point {s} (hs : StrictAnti s) :
    C.point s ∈ D.potential.dom ↔ ∀ k, D (C.cut k) ≠ ⊥
  point_mem (h : ∀ k, D (C.cut k) ≠ ⊥) {s} (hs : Antitone s) :
    C.point s ∈ D.potential.dom
  point_val (h : ∀ k, D (C.cut k) ≠ ⊥) {s} (hs : Antitone s) :
    D.potential (C.point s) = ∑ i, s i * (D.slice' (C.le i)).total
  grade_mem (h : ∀ k, D.Regular (C.cut k))
      {X : Score2 L} (hx : X ∈ D.potential.dom) (i) :
    X.slice2 (C.le i) ∈ (D.slice' (C.le i)).potential.dom
  grade_le (h : ∀ k, D.Regular (C.cut k))
      {X : Score2 L} (hx : X ∈ D.potential.dom) :
    D.potential X ≤ ∑ i, (D.slice' (C.le i)).potential (X.slice2 (C.le i))
  grade_eq (h : ∀ k, D.Regular (C.cut k))
      {X : Score2 L} (hx : X ∈ D.potential.dom) (ha : C.Aligned X) :
    D.potential X = ∑ i, (D.slice' (C.le i)).potential (X.slice2 (C.le i))
  hn_grid (h : C.Samples D.hn) : D.gridEnergy C = D.energy
  hn_slice (h : C.Samples D.hn) (i) :
    D.hn2.slice2 (C.le i) = (D.slice' (C.le i)).hn2
  hn_point_val (h : C.Samples D.hn) {s} (hs : Antitone s) :
    D.potential (C.point s) = D.hn2.pair (C.point s)
  hn_residual (h : C.Samples D.hn) {s} (hs : Antitone s) :
    D.residual C s = ENNReal.ofReal (dist D.hn2 (C.point s) ^ 2)

/-- Slope calculus, including stability under monotonically relabeling scores. -/
structure SlopeFacts : Prop where
  point_iff {n : ℕ} (C : FlagChain L n) {s} (hs : StrictAnti s) {b : ℝ} (hb : 0 ≤ b) :
    D.potential.SlopeLe (C.point s) b ↔ D.gridEnergy C ≤ ENNReal.ofReal (b ^ 2)
  point_le {n : ℕ} (C : FlagChain L n) {s} (hs : Antitone s) {b : ℝ} (hb : 0 ≤ b)
      (he : D.gridEnergy C ≤ ENNReal.ofReal (b ^ 2)) :
    D.potential.SlopeLe (C.point s) b
  map {X Y : Score2 L} {b} (h : D.potential.SlopeLe X b)
      {f : ℝ → ℝ} (hf : Monotone f) (hy : Y.toScore = X.map f hf) :
    D.potential.SlopeLe Y b
  grid_iff (X : Score2 L) {b : ℝ} (hb : 0 ≤ b) :
    D.potential.SlopeLe X b ↔ ∀ {n : ℕ} (C : FlagChain L n),
      C.Samples X → D.gridEnergy C ≤ ENNReal.ofReal (b ^ 2)

universe u

class GridAPI : Prop where
  pf {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) (h : D.hn.L2) : D.PotentialFacts
  gf {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) (h : D.hn.L2) {n : ℕ} (C : FlagChain L n) : D.GradingFacts C
  sf {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) (h : D.hn.L2) : D.SlopeFacts
  samples_point {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (X : Score2 L) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (C : FlagChain L n) (s : Fin n → ℝ),
      StrictAnti s ∧ C.Samples X ∧ dist (C.point s) X < ε
  regular_tilt {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) (h : D.hn.L2) (X : Score2 L) (a : L) :
    (D + X.degree).Regular a ↔ D.Regular a
  slice_tilt {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) {x y} (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) (X : Score2 L) :
    (D + X.degree).slice' h = D.slice' h + (X.slice h).degree

export GridAPI (pf gf sf regular_tilt slice_tilt)

end Degree

end OAI.NumberTheory.Langlands
