module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cutoff
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Hub
public import OAI.NumberTheory.Langlands.OrdersVisible
public import OAI.NumberTheory.Langlands.Rules

/-!
# Cutoff on the double tube chart (and general clustered tubes)

To detect unmatched poses use an auxiliary permission on **all** positions:
nonidentity within clusters and empty across clusters. This admits
contraction per cluster as a morphism of permissions. Supports exhausting
these permissions give denominators (by the visibility lemma) that
eventually evaluate to zero for unmatched relative configurations. Since
positions coincide on the tube, such a denominator pulls to a denominator
on the tube, by order transport along the contraction.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory HeckeLFunctions Context Sites Filter

variable {k : Type} [Field k]

namespace Bunch

variable {G : Ground} {P : Permission G.Z} (b : Bunch G.Z P.n)

private def inspection : Permission G.Z where
  n := b.c.n
  pos := (b.rep ⟨0,P.pos⟩).pos
  perm q := {z | b.idx q.i = b.idx q.j ∧ z ≠ 1}
  isOpen q := by
    by_cases h : b.idx q.i = b.idx q.j
    · simpa [h] using (isOpen_ne_fun continuous_id
        (continuous_const (y := (1 : G.Z))))
    · simp [h]

private def contract : P ⟶ b.inspection where
  sub := toFree fun i => P.ctx.coord (b.idx i)
  respect := by
    rw [Permission.respect_iff]
    intro q z hz
    change _ ∧ z ≠ 1 at hz
    exact (Permission.allowed_eq hz.1).mpr (by simpa using Ne.symm hz.2)

private def spy : b.c ⟶ b.inspection.ctx := toFree b.c.coord

private theorem exhausted (Q : Permission G.Z) :
    ∃ S : ℕ → Q.Support G.Pt, ∀ q, ∀ z ∈ Q.perm q,
      ∀ᶠ j in atTop, z ∈ ((S j) (.graph q)).val := by
  have h (U : Set G.Z) (hU : IsOpen U) :
      ∃ S : ℕ → CompactsOn U, ∀ z ∈ U, ∀ᶠ j in atTop, z ∈ (S j).val := by
    let := hU.locallyCompactSpace
    refine ⟨fun j => ⟨⟨_,(isCompact_compactCovering U j).image continuous_subtype_val⟩,
      fun _ ⟨x, _, hx⟩ => hx ▸ x.property⟩, fun z hz => ?_⟩
    obtain ⟨j, hj⟩ := exists_mem_compactCovering (⟨z,hz⟩ : U)
    filter_upwards [eventually_ge_atTop j] with m hm
    exact ⟨_,compactCovering_subset _ hm hj,rfl⟩
  choose S hS using fun q => h _ (Q.isOpen q)
  exact ⟨fun j m => match m with
    | .unary _ => ⊥
    | .graph q => S q j, hS⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem unsafeSeq :
    ∃ S : ℕ → b.inspection.Support G.Pt, ∀ y, ¬ b.Matched y →
      ∀ᶠ j in atTop, ∀ x, b.c.Relative x y → ¬ Permission.Safe (S j) (b.spy.act x) := by
  obtain ⟨S, hS⟩ := exhausted b.inspection
  refine ⟨S, fun y hy => ?_⟩
  unfold Matched at hy
  push Not at hy
  obtain ⟨i,j,hij,hne⟩ := hy
  obtain ⟨q,hq,hne⟩ : ∃ q : PairIdx b.inspection.n,
      b.c.part.r q.i q.j ∧ y q.i ≠ y q.j := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact ⟨⟨i,j,h⟩,hij,hne⟩
    · exact (hne rfl).elim
    · exact ⟨⟨j,i,h⟩,b.c.part.symm' hij,hne.symm⟩
  filter_upwards [hS q _ ⟨b.part_iff.mp hq,div_ne_one.mpr hne⟩] with j hj
  intro x hx safe
  exact safe q (by simp only [spy,toFree_act,eval_coord,hx _ _ hq]; exact hj)

variable {g : Game G k} {A : Arena G} {s : Scores A g.R} [ContinuousConstSMul G.Z G.Pt]

set_option backward.isDefEq.respectTransparency.types false in
private theorem spy_denom (o : g.OrderRules s) (Q : g.Cut b.c)
    (hQ : Q.ker = g.clusterIdeal b) (r : g.Plan b.spy) {a}
    (ha : (g.powerOrders false s true b.inspection).Denom (g.board false true _) a) :
    (g.powerOrders false s true P).Denom Q.hub (Q.val (g.map r a)) := by
  have e : Q.Meld (b.column b.rep ≫ b.contract.sub) b.spy :=
    Q.meld_of_le fun i => by
      simp only [comp_label,contract,toFree_label,Subst.pull_coord,column_label,spy,hQ]
      exact g.seam_le_clusterIdeal b (b.idx_rep _)
  apply (o.powerSub false true b.contract).denom
  have := ha.pull (Q.arrow r e)
  change (_ : Orders _ _).Denom _ (Sites.coeff _ a) at this
  rw [Q.coeff_arrow] at this
  exact this

end Bunch

namespace Pairing.Kit

variable {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]

/-- Cutoffs on a cluster panel, invertible-meromorphic. -/
public theorem hubCutoff (o : K.g.OrderRules K.s) (v : K.g.SeesCurve K.s)
    (P : Permission K.G.Z) (b : Bunch K.G.Z P.n)
    (Q : K.g.Cut b.c) (hQ : Q.ker = K.g.clusterIdeal b) :
    ∃ x : ℕ → K.A b, K.Cutoff b x ∧ ∀ j,
      (K.g.powerOrders false K.s true P).Denom Q.hub (Q.val (x j)) := by
  obtain ⟨S,hS⟩ := b.unsafeSeq
  choose a t ha hv using fun j => v.powerVisCut false true _ (S j)
  let r := K.g.plan b.spy
  refine ⟨fun j => K.g.map r (a j), ?_, fun j =>
    b.spy_denom o Q hQ r (.basic (ha j))⟩
  intro y hy
  filter_upwards [hS y hy] with j hj
  intro x hx
  rcases hv j (b.spy.act x) with h | h
  · exact (hj x hx (v.powerSafe _ _ _ h)).elim
  · rw [K.g.read_map, h, map_zero]

public theorem hubCutoff_unary (o : K.g.OrderRules K.s) (v : K.g.SeesCurve K.s)
    (b : Bunch K.G.Z 1) (Q : K.g.Cut b.c) (hQ : Q.ker = K.g.clusterIdeal b) :
    ∃ x : ℕ → K.A b, K.Cutoff b x ∧ ∀ j,
      (K.g.yOrders false K.s true).Denom Q.hub (Q.val (x j)) := by
  obtain ⟨x,h,hx⟩ := hubCutoff o v (.single _) b Q hQ
  exact ⟨x,h,fun j => (o.powerOneSymm false true).denom (hx j)⟩

end Pairing.Kit

end OAI.NumberTheory.Langlands.FundamentalCurve
