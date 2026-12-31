module

public import OAI.NumberTheory.Langlands.WireSys.Resolution
public import OAI.NumberTheory.Langlands.WireSys.Tariff.Recurrence
import OAI.NumberTheory.Langlands.WireSys.Anchor
import OAI.NumberTheory.Langlands.CocycleUL
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.UL.ULAttained
import OAI.NumberTheory.Langlands.WireSys.ULFee
import OAI.NumberTheory.Langlands.WireSys.TariffAttain
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.RankUL.ULCompleteInput

/-!
# Resolving the fee recurrence

The edges in a resolution from time 0 to negative integers are tight, if
scalar fees are refinable and covariant. Applying recurrence, it suffices to
prove recovery along an ultrafilter, given anchored approximations of just
one event on two edges. In the ultraproduct apply the anchor lemma over the
zero-fee subsystem at a moving scale.
-/

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

open Filter Topology Multiplicative
open scoped Ac

attribute [local instance 90] polishSpace_of_lc

universe v
variable {C : Ac.{v}} [Tensor C] {S T : WireSys C}

/-- Flow covariance of fees. -/
@[expose] public def Tariff.Covariant (P : S.Tariff) (a : S.RightAct (Multiplicative ℝ)) : Prop :=
  ∀ {X} (x : S.pred X) (t s : ℝ),
    (P.fees (t+s)).fee (a.act (ofAdd s) x) = (P.fees t).fee x

namespace Resolution

variable [T.Independent] [T.Attained]
  {a : S.RightAct (Multiplicative ℝ)} {f : S.Emb T} {X : C}
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]
  (R : Resolution a f X G) {P : S.Tariff} (hc : P.Covariant a)

include hc

private theorem move (t s r b : ℝ) (D : Set G) :
    (P.fees (b+r)).fee ((R.edge (t+r) (s+r)).cell D) = (P.fees b).fee ((R.edge t s).cell D) := by
  rw [← R.act_edge]
  exact hc _ _ _

private theorem scales (D : Set G) :
    P.Scales (fun i j ↦ (R.edge (-i) (-j)).cell D) := by
  intro i j b
  simpa only [Nat.cast_add, Nat.cast_zero, neg_zero, neg_add_rev, zero_add, sub_eq_add_neg]
    using R.move hc 0 (-j) (-i) b D

private theorem diagonal
    {l : Filter ℕ} {b : ℕ → ℝ} (hb : Tendsto b l atTop)
    (t : ℕ → ℕ) (D : Set G) :
    Tendsto (fun i ↦ (P.fees (b i)).fee ((R.edge (-(t i)) (-(t i))).cell D)) l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ (P.fees _).fee.nonneg _) (fun i ↦ ?_)
    ((P.decay ((R.edge 0 0).cell D)).comp hb)
  change _ ≤ (P.fees (b i)).fee _
  rw [← R.move hc 0 0 (-(t i)), zero_add]
  exact P.anti _ (by simp)

variable [S.Independent] [S.Attained]
  (eff : EffectiveTheorem.{v}) {W : Set G} (k : DeckProbe W)
include eff k

private theorem ul_anchor
    (η : ℝ) (hη : η < S.mass (X ⊗ₒ X) * (haarProb G).real W)
    (U : UFrame ℕ) {b : ℕ → ℝ} (hb : Tendsto b U.f atTop)
    (t : Fin 3 → ℕ → ℕ)
    (cheap : ∀ i, i ≠ 0 →
      P.CheapApprox U.f b η (fun n ↦ (R.edge (-(t 0 n)) (-(t i n))).cell W))
    (D : Set G) :
    Tendsto (fun n ↦ (P.fees (b n)).fee
      ((R.edge (-(t 1 n)) (-(t 2 n))).cell D)) U.f (𝓝 0) := by
  obtain ⟨A, ⟨Q⟩⟩ := (bdd_const U S).exists_ul
  obtain ⟨B, ⟨V⟩⟩ := (bdd_const U T).exists_ul
  have := Q.toRankUL.complete_of_complete
  have := V.toRankUL.complete_of_complete
  have := Q.attained_of_complete (.of_forall fun _ ↦ inferInstance)
  have := V.attained_of_complete (.of_forall fun _ ↦ inferInstance)
  have := Q.independent
  have := V.independent
  have bpos : 0 < B.mass X := by rw [← V.diag.mass_eq]; exact R.pos
  obtain ⟨F,hF⟩ := Q.exists_fees (fun n ↦ P.fees (b n))
  let φ := Q.mapEmb V (fun _ ↦ f)
  let e := φ.comp F.clear.incl
  have := F.attainClosed_clear.attained
  let s i n : ℝ := -(t i n)
  -- slots live in B, mixed edges in A
  choose m hm lm using fun i ↦ V.exists_repLabel_of_law (fun n ↦ R.slot (s i n))
    (.of_forall fun _ ↦ R.law_slot _)
  choose p hp lp using fun i j ↦ Q.exists_repLabel_of_law
    (fun n ↦ R.edge (s i n) (s j n)) (.of_forall fun _ ↦ R.law_edge ..)
  have cross i j : φ.label (p i j) = (m i).cross (m j) :=
    (hm i).eq_cross (hm j)
      (((hp i j).mapEmb V _).congr (.of_forall fun _ ↦ R.label_edge ..))
  have zero i j : e.range.HasLabel ((m i).cross (m j)) ↔
      ∀ N, Tendsto (fun n ↦ (P.fees (b n)).fee
        ((R.edge (s i n) (s j n)).cell N)) U.f (𝓝 0) := by
    rw [← cross]
    dsimp only [e]
    rw [Emb.range_comp, Emb.range_incl, Emb.hasLabel_image_label]
    refine forall_congr' fun N ↦ ?_
    rw [F.mem_clear, ← hp i j N]
    exact ⟨fun h ↦ by rw [← h]; exact hF _,
      fun h ↦ tendsto_nhds_unique (hF _) h⟩

  apply (zero 1 2).mp _ D
  apply anchor eff e bpos k m (fun i ↦ lm i bpos)
  · intro i
    exact (zero i i).mpr (R.diagonal hc hb _)
  · intro g
    refine ⟨V.mapEmb V (fun _ ↦ R.d.act (1,g⁻¹)), ?_, fun i ↦ ?_⟩
    · suffices (V.mapEmb V (fun _ ↦ R.d.act (1,g⁻¹))).comp φ = φ by
        rw [show e = _ from rfl, ← Emb.comp_assoc, this]
      refine Emb.ext (fun x ↦ ?_)
      obtain ⟨z,rfl⟩ := Q.surj x
      simp only [φ, Emb.comp_app, UL.mapEmb_cls]
      exact congrArg V.cls (funext fun i ↦ congrArg (fun e : S.Emb T ↦ e (z i)) (R.fix _))
    · exact ((hm i).mapEmb V _).unique
        (((hm i).map (· * g) (measurable_id.mul_const _)).congr
          (.of_forall fun n ↦ by rw [R.deck_slot, inv_inv]; rfl))
  · intro i hi
    obtain ⟨z,hd,hz⟩ := cheap i hi
    rw [← cross]
    have hz : F.clear.mem (Q.cls z) := tendsto_nhds_unique (hF z) hz
    refine ⟨⟨_,hz⟩, ?_⟩
    change dist (φ ((p 0 i).cell W)) (φ (Q.cls z)) < rk (φ ((p 0 i).cell W))
    rw [φ.dist_app, φ.rk_app]
    have he := (p 0 i).measureReal_eq_mul_law W
    have apos : 0 < A.mass X := by rw [φ.mass_eq]; exact bpos
    rw [lp _ _ (by rw [A.mass_tensor]; exact mul_pos apos apos),
      Meter.measureReal_apply _ k.meas, A.rk_bot, sub_zero, sub_zero, A.rk_top,
      ← Q.diag.mass_eq] at he
    rw [he, ← hp 0 i]
    exact lt_of_le_of_lt (le_of_tendsto' (Q.tendsto_dist ..) hd) hη

private theorem recovers (U : UFrame ℕ)
    (η : ℝ) (hη : η < S.mass (X ⊗ₒ X) * (haarProb G).real W) (D : Set G) :
    P.Recovers U.f (fun i j ↦ (R.edge (-i) (-j)).cell W)
      η (fun m ↦ (R.edge (-(0:ℕ)) (-m)).cell D) := by
  intro b hb u m h₁ h₂
  let t : Fin 3 → ℕ → ℕ := fun i ↦ if i = 0 then u else if i = 1 then fun _ ↦ 0 else m
  refine R.ul_anchor hc eff k η hη U hb t (fun i hi ↦ ?_) D
  unfold t
  rw [ite_eq_left rfl, ite_eq_right hi]
  split
  · exact h₁
  · exact h₂

omit k in
public theorem tight_edge (hp : P.Refinable) (D : Set G) :
    P.UniformTight (fun n ↦ (R.edge 0 (-n)).cell D) := by
  obtain ⟨W,k⟩ := exists_probe G
  obtain ⟨η,hη,h⟩ := exists_between (mul_pos (show 0 < S.mass (X ⊗ₒ X) by
    rw [S.mass_tensor]; exact mul_pos R.pos_base R.pos_base) k.pos)
  have ht := Tariff.recurrence_self hp UFrame.omega_le_atTop (R.scales hc W) hη
    (R.recovers hc eff k _ η h W)
  simpa only [Nat.cast_zero, neg_zero] using
    (R.recovers hc eff k _ η h D).uniform UFrame.omega_le_atTop ht hη.le

end OAI.NumberTheory.Langlands.WireSys.Resolution
