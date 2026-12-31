module

public import OAI.NumberTheory.Langlands.RankLimit.Relaxes.Relax
public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.Topology.Semicontinuity.Basic
public import OAI.NumberTheory.Langlands.RankedDegree
import Mathlib.Topology.Metrizable.Urysohn
import OAI.NumberTheory.Langlands.UFrame.ClosedRange
import Mathlib.Data.EReal.Inv
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Relaxation of degrees on rank limits

Completing `Relaxes.Relax`: existence of the relaxation (under countable
incompleteness), preservation of supermodularity, profit convergence.
No assumption of surjectivity. The relaxation is set to ⊥ outside the range.
-/

noncomputable section

/-!
## Raw value before relaxation, and attainment
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankLimit

open Filter Topology

variable {I : Type*} {U : UFrame I} {L : I → Type*} {M : Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M]
  {c : I → ℝ} (T : RankLimit U L c M) (d : ∀ i, L i → EReal) (e : M → EReal)

/-- Pointwise limit, before relaxation (with scaling as in `Relaxes`). -/
def val (_ : RankLimit U L c M) (d : ∀ i, L i → EReal) (x : ∀ i, L i) : EReal :=
  limUnder U.f fun i => ↑(c i) * d i (x i)

theorem tendsto_val (x : ∀ i, L i) :
    Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 (T.val d x)) :=
  (U.ultra.map _).le_nhds_lim

/-- A family attaining prescribed value on an output point. -/
structure Gets (x : ∀ i, L i) (y : M) : Prop where
  lim : T x = y
  ne : e y ≠ ⊥
  val : T.val d x = e y

variable {T d e}

theorem Gets.tendsto {x y} (h : T.Gets d e x y) :
    Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 (e y)) :=
  h.val ▸ T.tendsto_val d x

theorem Relaxes.le (h : T.Relaxes d e) (x : ∀ i, L i) : T.val d x ≤ e (T x) := by
  obtain ⟨_,a,b⟩ := h.upper x
  exact (tendsto_nhds_unique (T.tendsto_val d x) b).trans_le a

theorem Relaxes.exists_gets (h : T.Relaxes d e) {y} (hy : e y ≠ ⊥) :
    ∃ x, T.Gets d e x y := by
  obtain ⟨x,hx,t⟩ := h.attain y hy
  exact ⟨x,hx,hy,tendsto_nhds_unique (T.tendsto_val d x) t⟩

end OAI.NumberTheory.Langlands.RankLimit

/-!
## Existence of the relaxation
-/

namespace OAI.NumberTheory.Langlands.RankLimit

open Filter Topology

variable {I : Type*} {U : UFrame I} {L : I → Type*} {M : Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M]
  {c : I → ℝ} (T : RankLimit U L c M) (d : ∀ i, L i → EReal)

/-- Upper relaxation; the supremum is attained for countably incomplete U. -/
def relax (y : M) : EReal :=
  sSup {z | ∃ x, T x = y ∧ Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 z)}

theorem le_relax (x : ∀ i, L i) {z : EReal} (h : Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 z)) :
    z ≤ T.relax d (T x) := by
  apply le_sSup
  exact ⟨x,rfl,h⟩

theorem relax_le {y : M} {a : EReal}
    (h : ∀ x, T x = y → ∀ z, Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 z) → z ≤ a) :
    T.relax d y ≤ a :=
  sSup_le (by rintro z ⟨x,hx,ht⟩; exact h x hx z ht)

variable [U.CI]

private theorem closed_graph [MetricSpace M] [RankMetric M] :
    IsClosed {p : M × EReal | ∃ x, T x = p.1 ∧
      Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 p.2)} := by
  let g (i) (x : L i) := ↑(c i) * d i x
  let f x := (T x, limUnder U.f (fun i => g i (x i)))
  have lim x : Tendsto (fun i => g i (x i)) U.f (𝓝 (f x).2) := (U.ultra.map _).le_nhds_lim
  have h : {p : M × EReal | ∃ x, T x = p.1 ∧ Tendsto (fun i => g i (x i)) U.f (𝓝 p.2)}
      = Set.range f :=
    Set.Subset.antisymm
      (by rintro _ ⟨x,hx,ht⟩; exact ⟨x, Prod.ext hx (tendsto_nhds_unique (lim x) ht)⟩)
      (by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl,lim x⟩)
  rw [h]
  let := TopologicalSpace.metrizableSpaceMetric EReal
  refine U.closed_range f (fun i x y => max (c i * rdist x y) (dist (g i x) (g i y))) ?_
  intro a b
  rw [Prod.dist_eq, dist_eq_rdist]
  exact (T.tendsto_rdist a b).max ((lim a).dist (lim b))
theorem relax_attain {y : M} (hy : y ∈ Set.range T) :
    ∃ x, T x = y ∧ Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 (T.relax d y)) := by
  let := Ranked.metricSpace M
  have h := (T.closed_graph d).preimage (show Continuous (Prod.mk y) by fun_prop)
  obtain ⟨x,hx⟩ := hy
  let s := {z : EReal | ∃ x, T x = y ∧ Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 z)}
  have hn : s.Nonempty := ⟨_,x,hx,(U.ultra.map _).le_nhds_lim⟩
  exact IsClosed.sSup_mem hn h

theorem relaxes_relax : T.Relaxes d (T.relax d) where
  upper x :=
    let h : Tendsto (fun i => ↑(c i) * d i (x i)) U.f _ := (U.ultra.map _).le_nhds_lim
    ⟨_,T.le_relax d x h,h⟩
  attain y hy := by
    apply T.relax_attain
    by_contra hn
    exact hy (bot_unique (T.relax_le d fun x hx => False.elim (hn ⟨x,hx⟩)))

theorem usc_relax [MetricSpace M] [RankMetric M] :
    UpperSemicontinuous (T.relax d) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro z
  by_cases hz : z = ⊥
  · simp [hz]
  have h := isClosedMap_fst_of_compactSpace _
    ((T.closed_graph d).inter ((isClosed_Ici (a := z)).preimage continuous_snd))
  refine (congrArg IsClosed ?_).mp h
  ext y
  constructor
  · rintro ⟨⟨_,w⟩,⟨⟨x,e,t⟩,k⟩,rfl⟩
    change z ≤ _
    have u := T.le_relax d x t
    rw [e] at u
    exact le_trans k u
  · intro hy
    change z ≤ T.relax d y at hy
    exact ⟨⟨y,_⟩,⟨(T.relaxes_relax d).attain _ ((bot_lt_iff_ne_bot.mpr hz).trans_le hy).ne',hy⟩,rfl⟩

omit [U.CI] in
theorem Relaxes.eq_relax {T : RankLimit U L c M} {d : ∀ i, L i → EReal} {e : M → EReal}
    (h : T.Relaxes d e) : e = T.relax d := by
  funext y
  apply le_antisymm
  · by_cases hy : e y = ⊥
    · exact hy.trans_le bot_le
    obtain ⟨x,rfl,t⟩ := h.attain y hy
    exact T.le_relax d x t
  · apply T.relax_le
    rintro x rfl z t
    obtain ⟨_,a,b⟩ := h.upper x
    exact (tendsto_nhds_unique t b).trans_le a

end OAI.NumberTheory.Langlands.RankLimit

end

/-!
## Relaxation preserves supermodularity; nested attainment
-/

public section

namespace OAI.NumberTheory.Langlands.RankLimit.Relaxes

open scoped Topology

variable {I : Type*} {U : UFrame I} {L : I → Type*} {M : Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M]
  {c : I → ℝ} {T : RankLimit U L c M} {d : ∀ i, L i → EReal} {e : M → EReal}
  (h : T.Relaxes d e)
  (hne : ∀ y, e y ≠ ⊤)
  (hs : ∀ᶠ i in U.f, Supermodular (d i))

include h hne hs

theorem supermodular_val : Supermodular (T.val d) := by
  have hn (x) : T.val d x ≠ ⊤ := ((h.le x).trans_lt (lt_top_iff_ne_top.mpr (hne _))).ne
  have ht (x y) : Filter.Tendsto (fun i => ↑(c i) * d i (x i) + ↑(c i) * d i (y i))
      U.f (𝓝 (T.val d x + T.val d y)) :=
    Filter.Tendsto.comp
      (EReal.continuousAt_add (p := (T.val d x, T.val d y)) (.inl (hn x)) (.inr (hn y)))
      ((T.tendsto_val d x).prodMk_nhds (T.tendsto_val d y))
  intro x y
  apply le_of_tendsto_of_tendsto (ht x y) (ht _ _)
  filter_upwards [T.nonneg,hs] with i hi hm
  have hn : 0 ≤ (c i : EReal) := by exact_mod_cast hi
  rw [← EReal.left_distrib_of_nonneg_of_ne_top hn (EReal.coe_ne_top _),
    ← EReal.left_distrib_of_nonneg_of_ne_top hn (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left (hm _ _) hn

theorem supermodular : Supermodular e := by
  intro y z
  by_cases hy : e y = ⊥
  · simp [hy]
  by_cases hz : e z = ⊥
  · simp [hz]
  obtain ⟨a,ha⟩ := h.exists_gets hy
  obtain ⟨b,hb⟩ := h.exists_gets hz
  rw [← ha.val, ← hb.val, ← ha.lim, ← hb.lim, ← map_sup, ← map_inf]
  exact (h.supermodular_val hne hs a b).trans (add_le_add (h.le _) (h.le _))

theorem uncross_le {a b y z} (ha : T.Gets d e a y) (hb : T.Gets d e b z) (hyz : y ≤ z) :
    T.Gets d e (a ⊓ b) y ∧ T.Gets d e (a ⊔ b) z := by
  have h₁ : T (a ⊓ b) = y := by rw [map_inf, ha.lim, hb.lim, inf_eq_left.mpr hyz]
  have h₂ : T (a ⊔ b) = z := by rw [map_sup, ha.lim, hb.lim, sup_eq_right.mpr hyz]
  have q := h.supermodular_val hne hs a b
  rw [ha.val,hb.val,add_comm (e y)] at q
  have cy : AddLECancellable (e y) := by
    rw [← EReal.coe_toReal (hne _) ha.ne]
    exact EReal.addLECancellable_coe _
  have cz : AddLECancellable (e z) := by
    rw [← EReal.coe_toReal (hne _) hb.ne]
    exact EReal.addLECancellable_coe _
  have uy := (h.le _).trans_eq (congrArg e h₁)
  have uz := (h.le _).trans_eq (congrArg e h₂)
  refine ⟨⟨h₁,ha.ne,uy.antisymm ?_⟩,⟨h₂,hb.ne,uz.antisymm ?_⟩⟩
  · exact cz.add_le_add_iff_left.mp (q.trans (add_le_add uz le_rfl))
  · exact cy.add_le_add_iff_right.mp (q.trans (add_le_add le_rfl uy))

theorem exists_gets_pair {y z} (hy : e y ≠ ⊥) (hz : e z ≠ ⊥) (hyz : y ≤ z) :
    ∃ a b, a ≤ b ∧ T.Gets d e a y ∧ T.Gets d e b z := by
  obtain ⟨a,ha⟩ := h.exists_gets hy
  obtain ⟨b,hb⟩ := h.exists_gets hz
  exact ⟨_,b,inf_le_right,(h.uncross_le hne hs ha hb hyz).1,hb⟩

end OAI.NumberTheory.Langlands.RankLimit.Relaxes

/-!
## Passing the supremum through relaxation
-/

namespace OAI.NumberTheory.Langlands.RankLimit.Relaxes

open Filter Topology

private theorem mul_iSup {J : Type*} [Nonempty J] (f : J → EReal) {c : ℝ} (hc : 0 ≤ c) :
    (c : EReal) * (⨆ j, f j) = ⨆ j, (c : EReal) * f j := by
  rcases hc.eq_or_lt with h|h
  · simp [← h]
  have g : GaloisConnection (fun x : EReal => (c : EReal) * x)
      (fun y => (↑(c⁻¹) : EReal) * y) := by
    intro x y
    constructor
    · intro k
      refine le_trans ?_ (mul_le_mul_of_nonneg_left k
        (show 0 ≤ (↑(c⁻¹) : EReal) by exact_mod_cast (inv_nonneg.mpr hc)))
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ h.ne', EReal.coe_one, one_mul]
    · intro k
      refine le_trans (mul_le_mul_of_nonneg_left k (by exact_mod_cast hc)) ?_
      rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ h.ne', EReal.coe_one, one_mul]
  exact g.l_iSup

variable {I : Type*} {U : UFrame I} {L : I → Type*} {M : Type*}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M]
  {c : I → ℝ} {T : RankLimit U L c M} {d : ∀ i, L i → EReal} {e : M → EReal}

theorem tendsto_iSup (h : T.Relaxes d e) :
    Tendsto (fun i => (c i : EReal) * (⨆ x, d i x)) U.f (𝓝 (⨆ y, e y)) := by
  suffices t : Tendsto (fun i => ⨆ x, (c i : EReal) * d i x) U.f (𝓝 (⨆ y, e y)) from
    t.congr' (T.nonneg.mono fun _ hi => (mul_iSup _ hi).symm)
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨y,hy⟩ := lt_iSup_iff.mp hb
    obtain ⟨x,_,t⟩ := h.attain y ((bot_le.trans_lt hy).ne')
    filter_upwards [t.eventually (lt_mem_nhds hy)] with i hi
    exact lt_iSup_iff.mpr ⟨_,hi⟩
  · intro b hb
    obtain ⟨b',h₁,h₂⟩ := exists_between hb
    by_contra hn
    have hh : ∀ᶠ i in U.f, b' < ⨆ x, (c i : EReal) * d i x := by
      rw [← Ultrafilter.eventually_not] at hn
      exact hn.mono fun _ hi => h₂.trans_le (not_lt.mp hi)
    simp_rw [lt_iSup_iff] at hh
    obtain ⟨x,hx⟩ := U.eventually_exists.mp hh
    obtain ⟨z,hz,t⟩ := h.upper x
    exact h₁.not_ge ((ge_of_tendsto t (hx.mono fun _ hi => hi.le)).trans
      (hz.trans (le_iSup _ _)))

theorem bonus (h : T.Relaxes d e) (b : ∀ i, L i → ℝ) (a : M → ℝ)
    (lim : ∀ x, Tendsto (fun i => c i * b i (x i)) U.f (𝓝 (a (T x)))) :
    T.Relaxes (fun i z => d i z + b i z) (fun y => e y + a y) := by
  have step (x) {z} (t : Tendsto (fun i => (c i : EReal) * d i (x i)) U.f (𝓝 z)) :
      Tendsto (fun i => (c i : EReal) * (d i (x i) + b i (x i))) U.f (𝓝 (z + a (T x))) := by
    refine (Tendsto.comp (EReal.continuousAt_add (p := (z, a (T x)))
        (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
      (t.prodMk_nhds (EReal.tendsto_coe.mpr (lim x)))).congr' ?_
    filter_upwards [T.nonneg] with i hi
    change (c i : EReal) * d i (x i) + (↑(c i * b i (x i))) = _
    rw [EReal.coe_mul, EReal.left_distrib_of_nonneg_of_ne_top
      (show 0 ≤ (c i : EReal) by exact_mod_cast hi) (EReal.coe_ne_top _)]
  constructor
  · intro x
    obtain ⟨_,hz,t⟩ := h.upper x
    exact ⟨_,add_le_add hz le_rfl,step x t⟩
  · intro y hy
    obtain ⟨x,rfl,t⟩ := h.attain y (EReal.add_ne_bot_iff.mp hy).1
    exact ⟨_,rfl,step x t⟩

end OAI.NumberTheory.Langlands.RankLimit.Relaxes

/-!
## Profit convergence under relaxation
-/

namespace OAI.NumberTheory.Langlands.RankLimit.Relaxes

open Filter Topology

variable {I : Type*} {U : UFrame I} {L : I → Type*} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [CompleteLattice M] [Ranked M]
  {c : I → ℝ} {T : RankLimit U L c M}
  {D : ∀ i, Degree (L i)} {E : Degree M}

theorem net (h : T.Relaxes (fun i => (D i).toFun) E.toFun)
    {s : I → ℝ} {t} (ht : Tendsto s U.f (𝓝 t)) :
    T.Relaxes (fun i => (D i).net (s i)) (E.net t) := by
  have lim (x) := (ht.mul (T.tendsto_rk x)).neg
  have h' := h.bonus (fun i z => -(s i * rk z)) (fun y => -(t * rk y)) <| fun x =>
    (lim x).congr (fun i => by rw [mul_left_comm (s i), mul_neg])
  unfold Degree.net
  simpa only [sub_eq_add_neg, EReal.coe_neg] using h'

theorem tendsto_profit [∀ i, CutOK (L i)] [CutOK M]
    (h : T.Relaxes (fun i => (D i).toFun) E.toFun)
    {s : I → ℝ} {t} (ht : Tendsto s U.f (𝓝 t)) :
    Tendsto (fun i => c i * (D i).profit (s i)) U.f (𝓝 (E.profit t)) := by
  rw [← EReal.tendsto_coe]
  simp only [EReal.coe_mul, Degree.coe_profit]
  exact (h.net ht).tendsto_iSup

end OAI.NumberTheory.Langlands.RankLimit.Relaxes
