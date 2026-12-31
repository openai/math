module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Grid.BadAxes
import OAI.NumberTheory.Langlands.Tensor.TopologyCompact

/-!
# Perfect solutions by compactness

Locals now realize the metric exactly; the bill bound survives.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Grid Finset Filter Price
open scoped Topology

variable {X K : Type} [PseudoMetricSpace X] [Field K]

public structure Perfect [SMul ℝ X]
    (P : Round K → Prop) (p : Price X K) : Prop where
  metric : p.MetricLaw .trivial
  homogeneous : p.Homogeneous
  witnesses : ∀ R, P R → ∀ x, ∃ q,
    Allowed R p q ∧ (∀ j, (q j).MetricLaw (R.tariff j)) ∧ bill R p q x ≤ 0

section

variable {I : Type*} {τ : Tariff K}

private theorem limit (U : Ultrafilter I)
    (f : I → Price X K) (hl : ∀ i, (f i).Law τ)
    (hb : ∀ i x y, (f i).gap τ x y ≤ dist x y) :
    ∃ p, p.Law τ ∧ Tendsto f U (𝓝 p) := by
  obtain ⟨p,hp,h⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_law_gap_le τ dist) (U.map f)
    (le_principal_iff.mpr (show ∀ᶠ i in (U : Filter I),
      (f i).Law τ ∧ ∀ x y, (f i).gap τ x y ≤ dist x y from
      Eventually.of_forall fun i => ⟨hl i,hb i⟩))
  exact ⟨p,hp.1,h⟩

omit [PseudoMetricSpace X] in
private theorem tendsto_value {L : Filter I} {f : I → Price X K} {p}
    (h : Tendsto f L (𝓝 p)) (hl : ∀ i, (f i).Law τ) (hp : p.Law τ) (x) :
    Tendsto (fun i => value (f i) x) L (𝓝 (value p x)) := by
  apply WithBot.isEmbedding_coe.tendsto_nhds_iff.mpr
  simp only [Function.comp_def,←value_cast (hl _),←value_cast hp]
  exact ((continuous_price x.val).tendsto p).comp h

public theorem perfect_limit [SMul ℝ X] [Nonempty X]
    (P : Round K → Prop)
    (L : Filter I) [L.NeBot] (f : I → Price X K)
    (hl : ∀ i, (f i).Law .trivial)
    (hb : ∀ i x y, (f i).gap .trivial x y ≤ dist x y)
    (hd : ∀ x y, Tendsto (fun i => (f i).gap .trivial x y) L (𝓝 (dist x y)))
    (hh : ∀ i, (f i).Homogeneous)
    (hw : ∀ R, P R → ∀ x, ∃ g : I → R.Place → Price X K,
      (∀ i, Allowed R (f i) (g i)) ∧
      ∀ u v k, 0 ≤ k → ∀ ε, 0 < ε →
        ∀ᶠ i in L, bill R (f i) (g i) x + k * tax R (g i) u v ≤ ε) :
    ∃ p : Price X K, Perfect P p := by
  obtain ⟨p,hp,h⟩ := limit (Ultrafilter.of L) f hl hb
  have pm : p.MetricLaw .trivial :=
    ⟨hp,fun x y => tendsto_nhds_unique (tendsto_gap h hp.toWeakLaw _ _)
      ((hd _ _).mono_left (Ultrafilter.of_le L))⟩
  refine ⟨p,pm,isClosed_homogeneous.mem_of_tendsto h (Eventually.of_forall hh),
    fun R hR x => ?_⟩
  obtain ⟨g,hg,he⟩ := hw R hR x
  choose q hq tq using fun j => limit (Ultrafilter.of L) (fun i => g i j)
    (fun i => (hg i j).law)
    (fun i u v => ((hg i j).gap_le (hl i) (R.na j) u v).trans (hb i u v))
  have t (j) (y) : Tendsto (fun i => deficit (f i) (g i j) (R.tariff j) y)
      (Ultrafilter.of L) (𝓝 (deficit p (q j) (R.tariff j) y)) :=
    (tendsto_value h hl hp y).sub ((tendsto_value (tq j) (fun i => (hg i j).law)
      (hq j) y).sub tendsto_const_nhds)
  have allow : Allowed R p q := fun j => ⟨hq j,fun y =>
    ge_of_tendsto (t j y) (Eventually.of_forall fun i => (hg i j).dominated y)⟩
  have b (u v k) (hk : 0 ≤ k) : bill R p q x + k * tax R q u v ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    refine le_of_tendsto ?_ ((he u v k hk ε hε).filter_mono (Ultrafilter.of_le L))
    refine Tendsto.add ?_ (tendsto_const_nhds.mul ?_)
    · exact (tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (t j x))).sub
        tendsto_const_nhds
    · exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul
        (tendsto_const_nhds.sub ((tendsto_gap (tq j) (hq j).toWeakLaw u v).pow 2))
  refine ⟨q,allow,fun j => ⟨hq j,fun u v => ?_⟩,
    by simpa using b Classical.ofNonempty Classical.ofNonempty 0 le_rfl⟩
  have tz : tax R q u v ≤ 0 := by
    by_contra! ht
    obtain ⟨n,hn⟩ := exists_nat_gt (-(bill R p q x) / tax R q u v)
    rw [div_lt_iff₀ ht] at hn
    linarith [b u v n (Nat.cast_nonneg _)]
  have tz' := le_antisymm tz (tax_nonneg pm allow _ _)
  have hj := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (R.pos i).le (loss_nonneg pm allow i u v))).mp tz' j (mem_univ _)
  exact (sq_eq_sq₀ ((hq j).gap_nonneg _ _) dist_nonneg).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (R.pos j).ne')).symm

end

public theorem grid [Zero X] [MulAction ℝ X]
    [PlacementAPI] [CurvatureAPI] [ExtensionAPI]
    (P : Round K → Prop) (fr : Frame X)
    (old : ∀ m : ℕ, ∃ p : Price (ArraySpace (Fin (m^2)) X) K, Successful P p) :
    ∃ p : Price X K, Perfect P p := by
  classical
  let I := Finset ({R // P R} × Ticket X K) × Finset X × ℕ
  let S (i : I) := insert 0 i.2.1
  have non (i) : Nonempty (S i) := ⟨⟨0,mem_insert_self ..⟩⟩
  let k (i : I) : ℝ := i.2.2
  have hk (i) : 0 ≤ k i := Nat.cast_nonneg _
  choose f hf he using fun i : I =>
    finite_pass fr old (fun u : S i => u.val) (hk i)
      (one_div_pos.mpr (add_pos_of_nonneg_of_pos (hk i) one_pos))
      (fun t : i.1 => t.val.1.val) (fun t => t.val.1.property) (fun t => t.val.2)
  have : Nonempty X := ⟨0⟩
  refine perfect_limit P atTop f (fun i => (hf i).metric.toLaw)
    (fun i u v => ((hf i).metric.gap_eq _ _).le) ?_ (fun i => (hf i).homogeneous) ?_
  · intro u v
    simp only [(hf _).metric.gap_eq]
    exact tendsto_const_nhds
  intro R hR x
  let t : {R // P R} × Ticket X K := (⟨R,hR⟩,x)
  have hw (i : I) : ∃ g, Allowed R (f i) g ∧ (t ∈ i.1 →
      bill R (f i) g x + k i * ∑ u : S i × S i, tax R g u.1.val u.2.val ≤ 1/(k i + 1)) := by
    by_cases hi : t ∈ i.1
    · obtain ⟨g,a,b⟩ := he i ⟨t,hi⟩
      exact ⟨g,a,fun _ => b⟩
    · obtain ⟨g,a,_⟩ := (hf i).budget R hR x
      exact ⟨g,a,fun h => (hi h).elim⟩
  choose g hg b using hw
  refine ⟨g,hg,fun u v c _ ε hε => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max c (1/ε))
  filter_upwards [eventually_ge_atTop (({t},{u,v},n) : I)] with i hi
  obtain ⟨hc,hε'⟩ := max_lt_iff.mp (hn.trans_le (Nat.cast_le.mpr hi.2.2))
  change c < k i at hc
  have hu : u ∈ S i := mem_insert_of_mem (hi.2.1 (by simp))
  have hv : v ∈ S i := mem_insert_of_mem (hi.2.1 (by simp))
  have l := single_le_sum (fun w : S i × S i => fun (_ : w ∈ univ) =>
    tax_nonneg (hf i).metric (hg i) w.1.val w.2.val)
    (mem_univ (⟨u,hu⟩,⟨v,hv⟩))
  refine (add_le_add le_rfl (mul_le_mul hc.le l
    (tax_nonneg (hf i).metric (hg i) _ _) (hk i))).trans
    ((b i (hi.1 (mem_singleton_self _))).trans ?_)
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (hk i) one_pos), mul_comm, ←div_le_iff₀ hε]
  exact hε'.le.trans (le_add_of_nonneg_right zero_le_one)

/-- Limits via homogeneous, short projections. -/
public theorem perfect_project [Nonempty X] [SMul ℝ X]
    {I : Type*} (L : Filter I) [L.NeBot] {Y : I → Type}
    [∀ i, PseudoMetricSpace (Y i)] [∀ i, SMul ℝ (Y i)]
    (f : ∀ i, X → Y i)
    (hb : ∀ i u v, dist (f i u) (f i v) ≤ dist u v)
    (hd : ∀ u v, Tendsto (fun i => dist (f i u) (f i v)) L (𝓝 (dist u v)))
    (hh : ∀ i (t : ℝ), 0 < t → ∀ u, f i (t • u) = t • f i u)
    (P : Round K → Prop)
    (old : ∀ i, ∃ p : Price (Y i) K, Perfect P p) :
    ∃ p : Price X K, Perfect P p := by
  choose p hp using old
  refine perfect_limit P L (fun i => (p i).along (f i))
    (fun i => (hp i).metric.toLaw.along _) ?_ ?_
    (fun i => homogeneous_along (hp i).homogeneous (hh i)) ?_
  · intro i u v
    rw [along_gap,(hp i).metric.gap_eq]
    exact hb ..
  · simp only [along_gap,(hp _).metric.gap_eq]
    exact hd
  intro R hR x
  choose q hq m b using fun i => (hp i).witnesses R hR (x.map (f i))
  refine ⟨_,fun i j => (hq i j).along (f i),fun u v k _ ε hε => ?_⟩
  have t : Tendsto (fun i => k * tax R (fun j => (q i j).along (f i)) u v) L (𝓝 0) := by
    simp only [tax,loss,along_gap,(m _ _).gap_eq,←sum_mul,R.total,one_mul]
    rw [show (0 : ℝ) = k * (dist u v ^ 2 - dist u v ^ 2) by ring]
    exact (tendsto_const_nhds (x:=k)).mul
      ((tendsto_const_nhds (x:=dist u v ^ 2)).sub ((hd u v).pow 2))
  filter_upwards [t.eventually (gt_mem_nhds hε)] with i hi
  rw [← bill_map]
  exact (add_le_of_nonpos_left (b i)).trans hi.le

end OAI.NumberTheory.Langlands.Tensor.Branching
