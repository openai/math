module

public import OAI.NumberTheory.Langlands.Profile.Cell
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
import OAI.NumberTheory.Langlands.TimeGroup.Skew

/-!
# Approximating layers by Lie layers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Filter Topology _root_.MeasureTheory TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]

open Profile

omit [T2Space K] [SecondCountableTopology K] in
private lemma tendsto_subset (U : Cell K) (V : ℕ → Cell K)
    (h : (∀ n, U ≤ V n) ∨ (∀ n, V n ≤ U))
    (ht : Tendsto (fun n => kappa K (V n : Set (TimeGroup K))) atTop (𝓝 (kappa K (U : Set (TimeGroup K))))) (a : ℝ) :
    Tendsto (fun n => (V n).layer a) atTop (𝓝 (U.layer a)) := by
  have aux (W : Cell K) : (W.layer a).mass = W.size * max a 0 := by
    have e : W.layer a = W.layer (max a 0) := by
      ext z; simp [Cell.coe_layer]
    rw [e, W.mass_layer (le_max_right ..)]
  have hm : Tendsto (fun n => ((V n).layer a).mass) atTop (𝓝 (U.layer a).mass) := by
    simp only [aux]
    exact ((ENNReal.tendsto_toReal U.measure_lt_top.ne).comp ht).mul_const _
  rw [tendsto_iff_dist_tendsto_zero]
  rcases h with h|h
  · have e (n) := dist_of_le (Cell.layer_mono (h n) (le_refl a))
    simp_rw [fun n => (dist_comm ..).trans (e n)]
    simpa using hm.sub_const (U.layer a).mass
  · simp_rw [fun n => dist_of_le (Cell.layer_mono (h n) (le_refl a))]
    simpa using (tendsto_const_nhds (x := (U.layer a).mass)).sub hm

private lemma inner_cells (U : Cell K) :
    ∃ V : ℕ → Cell K, (∀ n, V n ≤ U) ∧ (∀ n, IsCompact (V n : Set (TimeGroup K))) ∧
      ∀ a, Tendsto (fun n => (V n).layer a) atTop (𝓝 (U.layer a)) := by
  by_cases hz : kappa K (U : Set (TimeGroup K)) = 0
  · refine ⟨fun _ => ⊥, fun _ => bot_le, fun _ => isCompact_empty,
      tendsto_subset _ _ (.inr fun _ => bot_le) ?_⟩
    simp only [hz, Cell.coe_bot, measure_empty]
    exact tendsto_const_nhds
  · obtain ⟨c, _, hc, ht⟩ := exists_seq_strictMono_tendsto' (bot_lt_iff_ne_bot.mpr hz)
    choose S hs hsc hsm using fun n =>
      U.measurableSet_coe.exists_lt_isCompact_of_ne_top U.measure_lt_top.ne (hc n).2
    let V (n) : Cell K :=
      ⟨S n, (hsc n).measurableSet, (hsc n).closure⟩
    refine ⟨V, hs, hsc, tendsto_subset _ _ (.inr hs) ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => (hsm n).le) (fun n => measure_mono (hs n))

/-- Induction for a closed predicate on layers, preserving scale constraints. -/
theorem cell_induction_lie (P : Cell K → Prop) (I : Set ℝ)
    (closed : ∀ (U : Cell K) (V : ℕ → Cell K), (∀ n, P (V n)) →
      (∀ a, Tendsto (fun n => (V n).layer a) atTop (𝓝 (U.layer a))) → P U)
    (lie : ∀ (q : LieQuotient K) (W : Cell q.G), (∀ z ∈ W, scale z ∈ I) →
      ∀ U : Cell K, (∀ a, U.layer a = (W.layer a).pull q.proj) → P U)
    (U : Cell K) (hU : ∀ z ∈ U, scale z ∈ I) : P U := by
  wlog hu : IsCompact (U : Set (TimeGroup K)) generalizing U
  · obtain ⟨V,hv,hc,ht⟩ := inner_cells U
    exact closed U V (fun n => this _ (fun z hz => hU z (hv n hz)) (hc n)) ht
  obtain ⟨q,hm,hq⟩ := LieQuotient.exists_cofinal K
  let Q (n) := TimeGroup.map (q n).proj
  have hc (n) := hu.image (map_continuous (Q n))
  have hd (n) := (TimePreserving.map (q n).proj).isProperMap.isCompact_preimage (hc n)
  let V (n) : Cell K :=
    ⟨Q n ⁻¹' (Q n '' U), (hd n).measurableSet, (hd n).closure⟩
  have hv (n) : U ≤ V n := fun x hx => ⟨x,hx,rfl⟩
  refine closed U V ?_ (tendsto_subset _ _ (.inl hv) ?_)
  · intro n
    let W : Cell (q n).G := ⟨Q n '' U, (hc n).measurableSet, (hc n).closure⟩
    refine lie (q n) W ?_ _ (fun _ => rfl)
    rintro _ ⟨x,hx,rfl⟩
    exact hU x hx
  · have e : (U : Set (TimeGroup K)) = ⋂ n, (V n : Set (TimeGroup K)) := by
      refine le_antisymm (Set.subset_iInter hv) ?_
      intro z hz
      choose x hx hx' using fun n => show Q n z ∈ Q n '' U from Set.mem_iInter.mp hz n
      apply hu.isClosed.mem_of_tendsto (f := x) (b := atTop) _ (Eventually.of_forall hx)
      suffices h : Tendsto (fun n => x n / z) atTop (𝓝 1) by simpa using h.mul_const z
      change Tendsto (fun n => ((x n).1 / z.1, (x n).2 / z.2)) _ (𝓝 (1,1))
      refine Tendsto.prodMk_nhds ?_ ?_
      · refine tendsto_const_nhds.congr (fun n => ?_)
        have he : (x n).1 = z.1 := by have := congrArg Prod.fst (hx' n); exact this
        simp [he]
      · intro A hA
        obtain ⟨r,hr⟩ := LieQuotient.exists_kernel_subset hA
        obtain ⟨k,hk⟩ := hq r
        refine (eventually_ge_atTop k).mono fun n hn => hr ?_
        exact LieQuotient.le_iff.mp (hk.trans (hm hn))
          (((q n).proj_eq _ _).mp (by have := congrArg Prod.snd (hx' n); exact this))
    rw [e]
    refine tendsto_measure_iInter_atTop (fun n => (V n).measurableSet_coe.nullMeasurableSet)
      ?_ ⟨0,(V 0).measure_lt_top.ne⟩
    rintro i j hij z ⟨x,hx,e⟩
    refine ⟨x,hx, ?_⟩
    apply Prod.ext
    · have := congrArg Prod.fst e; exact this
    · have e' : (q j).proj x.2 = (q j).proj z.2 := by have := congrArg Prod.snd e; exact this
      change (q i).proj x.2 = (q i).proj z.2
      simpa only [LieQuotient.projOfLE_proj] using
        congrArg (LieQuotient.projOfLE (hm hij)) e'

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
