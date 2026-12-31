module

public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Sequences

/-!
# Constructing a cut transform from finite approximations

A graph is given bounded ranks for pairwise joins on the approximating relation.
Saturated values extend by density, with a directed gap bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open Filter Topology Set

structure Diag (S T : Type*) [Lattice S] [Ranked S] [Lattice T] [Ranked T] where
  V : S → T → Prop
  r : ℝ
  c : ℝ
  pair : ∀ ⦃s t⦄, V s t → ∀ ⦃s' t'⦄, V s' t' → rk (t ⊔ t') ≤ c + r * rk (s ⊔ s')

namespace Diag

variable {S T : Type*} [Lattice S] [Ranked S] [Lattice T] [Ranked T]
variable (d : Diag S T) {s s' : S} {t t' : T}

def full (s : S) (t : T) := d.V s t ∧ rk t = d.c + d.r * rk s

def Extends (s : S) (t : T) : Prop :=
  rk t = d.c + d.r * rk s ∧ ∀ ⦃s' t'⦄, d.V s' t' → gap t' t ≤ d.r * gap s' s

variable {d}

theorem full.extends' (h : d.full s t) : d.Extends s t :=
  ⟨h.2, fun _ _ hv => by
    rw [gap_eq, gap_eq]
    linarith [d.pair hv h.1, h.2]⟩

variable [MetricSpace S] [RankMetric S] [MetricSpace T] [RankMetric T]

def Lim (d : Diag S T) (s : S) (t : T) := (s, t) ∈ closure {p | d.full p.1 p.2}

omit [RankMetric S] [RankMetric T] in
theorem full.lim (h : d.full s t) : d.Lim s t := subset_closure h

omit [RankMetric S] [RankMetric T] in
theorem Lim.induct (h : d.Lim s t) (P : S → T → Prop)
    (hc : IsClosed {p : S × T | P p.1 p.2}) (hp : ∀ s t, d.full s t → P s t) : P s t :=
  (@closure_minimal (S × T) _ _ _ (fun x hx => hp x.1 x.2 hx) hc) h

theorem Lim.extends' (h : d.Lim s t) : d.Extends s t := by
  refine ⟨?_, fun s' t' hv => ?_⟩
  · exact h.induct (fun s t => rk t = d.c + d.r * rk s)
      (isClosed_eq (continuous_rk.comp continuous_snd) (continuous_const.add
        (continuous_const.mul (continuous_rk.comp continuous_fst))))
      (fun _ _ hg => hg.2)
  · exact h.induct (fun s t => gap t' t ≤ d.r * gap s' s)
      (isClosed_le (continuous_gap.comp (continuous_const.prodMk continuous_snd))
        (continuous_const.mul (continuous_gap.comp (continuous_const.prodMk continuous_fst))))
      (fun _ _ hg => hg.extends'.2 hv)

theorem Lim.bound' (h : d.Lim s t) (k : d.Extends s' t') :
    gap t t' ≤ d.r * gap s s' :=
  h.induct (fun s t => gap t t' ≤ d.r * gap s s')
    (isClosed_le (continuous_gap.comp (continuous_snd.prodMk continuous_const))
      (continuous_const.mul (continuous_gap.comp (continuous_fst.prodMk continuous_const))))
    (fun _ _ hg => k.2 hg.1)

theorem Lim.bound (h : d.Lim s t) (k : d.Lim s' t') :
    gap t t' ≤ d.r * gap s s' := h.bound' k.extends'

theorem Lim.unique' (h : d.Lim s t) (k : d.Extends s t') : t = t' :=
  eq_of_le_of_rk_ge (by simpa using h.bound' k)
    ((k.1.trans h.extends'.1.symm).le)

theorem Lim.unique (h : d.Lim s t) (k : d.Lim s t') : t = t' := h.unique' k.extends'

theorem Lim.dist_le (h : d.Lim s t) (k : d.Lim s' t') :
    dist t t' ≤ d.r * dist s s' := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist, mul_add]
  exact add_le_add (h.bound k) (k.bound h)

theorem exists_lim [CompleteSpace T] (hs : s ∈ closure {v | ∃ u, d.full v u}) :
    ∃ t, d.Lim s t := by
  obtain ⟨f, hf, ht⟩ := mem_closure_iff_seq_limit.mp hs
  choose g hg using (show ∀ n, ∃ u, d.full (f n) u from hf)
  have hc : CauchySeq g := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun i => (hg i.1).lim.dist_le (hg i.2).lim)
      (by simpa using ((cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq).const_mul d.r))
  obtain ⟨t, hg'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨t, isClosed_closure.mem_of_tendsto (ht.prodMk_nhds hg')
    (Eventually.of_forall fun n => subset_closure (hg n))⟩

end Diag
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
