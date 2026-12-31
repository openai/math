module

public import OAI.NumberTheory.Langlands.Diagonal

/-! Diagonal tests using clear stripes only, via return applied after
time translations of the original rectangle tests. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac RankMetric

/-- Compactness input, to be proved in e.g. EC arithmetic. -/
class StripeReturn (R : Arith) : Prop where
  ret {A B : R.Bundle} (hA : A.Neutral) (hB : B.Neutral)
    {X Y : (A.tensor B).Cut}
    (hX : (A.tensor B).Clear X) (hY : (A.tensor B).Clear Y)
    {d : ℝ} {p : ℝ → A.Cut} {q : ℝ → B.Cut} (hp : A.Cheap p) (hq : B.Cheap q)
    (hle : ∀ t, X ≤ (p t).boxPlus (q t)) (heq : ∀ t, gap Y ((p t).boxPlus (q t)) = d) :
    ∃ p q, A.Clear p ∧ B.Clear q ∧ X ≤ p.boxPlus q ∧ gap Y (p.boxPlus q) = d

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [Arith.Compatible R]
variable {A B : R.Bundle}

private abbrev Test (X : (A.tensor B).Cut) :=
  { z : A.Cut × B.Cut // A.Clear z.1 ∧ B.Clear z.2 ∧ X ≤ z.1.boxPlus z.2 }

private abbrev stripes (X : (A.tensor B).Cut) : (A.tensor B).Cut :=
  ⨅ k : Test X, k.val.1.boxPlus k.val.2

section act

variable {P : PrimePlaces R} {s : Sample P G} (hs : s.Action)
  {X : (A.tensor B).Cut}
include hs

omit [Arith.Compatible R] in
private lemma box {p : A.Cut} {q : B.Cut} (hp : s.Core A p) (hq : s.Core B q) :
    s.Core (A.tensor B) (p.boxPlus q) ∧ ∀ z,
    s.act (A.tensor B) z (p.boxPlus q) = (s.act A z p).boxPlus (s.act B z q) := by
  have h := hs.core_tRight hp hq.neutral
  have k := hs.core_tLeft hq hp.neutral
  refine ⟨hs.core_sup h k, fun z => (hs.act_sup h k z).trans ?_⟩
  rw [hs.act_tRight hp hq.neutral, hs.act_tLeft hq hp.neutral]
  rfl

variable [IsTopologicalGroup G]

private lemma stripes_clear (hA : A.Neutral) (hB : B.Neutral) :
    (A.tensor B).Clear (stripes X) := by
  have hN := hA.tensor hB
  have H (k : Test X) := box hs (hs.core_clear hA k.property.1)
    (hs.core_clear hB k.property.2.1)
  refine hs.clear_of_fixed (hs.core_iInf hN (fun k => (H k).1)) fun z =>
    (hs.act_iInf hN (fun k => (H k).1) z).trans (iInf_congr fun k => ((H k).2 z).trans ?_)
  rw [hs.act_clear hA k.property.1, hs.act_clear hB k.property.2.1]

private lemma stripes_le [StripeReturn R] (hX : (A.tensor B).Clear X)
    {p : A.Cut} {q : B.Cut} (hp : s.Core A p) (hq : s.Core B q)
    (hle : X ≤ p.boxPlus q) :
    stripes X ≤ p.boxPlus q := by
  obtain ⟨hc, ha⟩ := box hs hp hq
  have hN := hp.neutral.tensor hq.neutral
  have hY := stripes_clear (X := X) hs hp.neutral hq.neutral
  have hle' (z : TimeGroup G) : X ≤ (s.act A z p).boxPlus (s.act B z q) := by
    rw [← ha z, ← hs.act_clear hN hX z]
    exact (hs.act_le_act (hs.core_clear hN hX) hc z).mpr hle
  have heq (z : TimeGroup G) := hs.gap_act (hs.core_clear hN hY) hc z
  simp only [ha, hs.act_clear hN hY] at heq
  obtain ⟨p', q', hp', hq', hle'', heq'⟩ := StripeReturn.ret hp.neutral hq.neutral
    hX hY hp.cheap hq.cheap (fun t => hle' _) (fun t => heq _)
  rw [← gap_eq_zero, ← heq', gap_eq_zero]
  exact iInf_le _ (⟨(p', q'), hp', hq', hle''⟩ : Test X)

end act

namespace VTape.Valid
variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [StripeReturn R] {t : VTape R G} (h : t.Valid) {v u : ℝ}
include h

private lemma diag (hv : 0 ≤ v) (hu : 0 ≤ u) (P : LProfile G) :
    t.diagonal v u P = stripes (t.diagonal v u P) := by
  refine le_antisymm (le_iInf fun k => k.property.2.2) ?_
  conv_rhs => rw [h.diagonal_eq_iInf hv hu]
  refine le_iInf fun T => ?_
  rw [h.pair.rectangles hv hu (P.trunc_lower T)]
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hab => ?_
  apply stripes_le h.act (h.clear_diagonal hv hu P) (h.sect.core_ker hv a)
    (h.sect.core_ker hu b)
  rw [h.diagonal_eq_iInf hv hu]
  exact iInf_le_of_le T (h.pair.diagonal_le hv hu hab)

/-- Diagonal test by clear stripes only. -/
theorem diagonal_stripes (hv : 0 ≤ v) (hu : 0 ≤ u) (P : LProfile G) :
    t.diagonal v u P =
      ⨅ p, ⨅ q, ⨅ _ : (t.k.T v).Clear p, ⨅ _ : (t.k.T u).Clear q,
        ⨅ _ : t.diagonal v u P ≤ p.boxPlus q, p.boxPlus q := by
  refine le_antisymm (le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun h => h) ((le_of_eq (h.diag hv hu P).symm).trans' ?_)
  exact le_iInf fun k => iInf_le_of_le k.val.1 (iInf_le_of_le k.val.2
    (iInf_le_of_le k.property.1 (iInf_le_of_le k.property.2.1 (iInf_le _ k.property.2.2))))

/-- Finite approximation by clear stripes. -/
theorem approx_diagonal (hv : 0 ≤ v) (hu : 0 ≤ u) (P : LProfile G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (p : Fin n → (t.k.T v).Cut) (q : Fin n → (t.k.T u).Cut),
      (∀ i, (t.k.T v).Clear (p i)) ∧ (∀ i, (t.k.T u).Clear (q i)) ∧
      t.diagonal v u P ≤ (⨅ i, (p i).boxPlus (q i)) ∧
      dist (t.diagonal v u P) (⨅ i, (p i).boxPlus (q i)) < ε := by
  classical
  let X := t.diagonal v u P
  let f (z : Test X) := z.val.1.boxPlus z.val.2
  let F (S : Finset (Test X)) := ⨅ z : S, f z.val
  have hm : Antitone F :=
    fun _S T hst => le_iInf fun z => iInf_le _ (⟨z.val, hst z.property⟩ : T)
  have heq : (⨅ S, F S) = X := by
    refine le_antisymm ?_ (le_iInf fun _ => le_iInf fun z => z.val.property.2.2)
    refine le_trans ?_ (h.diag hv hu P).ge
    exact le_iInf fun z => iInf_le_of_le ({z} : Finset _) (iInf_le _ (⟨z, by simp⟩ :
      ({z} : Finset (Test X))))
  have ht := tendsto_atTop_iInf hm
  rw [heq] at ht
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  let e := (Fintype.equivFin S).symm
  refine ⟨_, fun i => (e i).val.val.1, fun i => (e i).val.val.2,
    fun i => (e i).val.property.1, fun i => (e i).val.property.2.1,
    le_iInf fun i => (e i).val.property.2.2, ?_⟩
  change dist X (⨅ i, f (e i).val) < ε
  rw [e.iInf_comp (g := fun z => f z.val), dist_comm]
  exact hS

end VTape.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve
