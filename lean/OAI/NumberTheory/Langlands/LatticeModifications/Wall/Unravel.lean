module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Travel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Win
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Honors
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedGrade
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.State
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Translate

/-!
# Test the trace formula at the generating marked cycles

`Intones` is the hypothesis that an offer on a cycle satisfies
particular sector formulas (as songs) on the winning regions. We
prove this determines the WT evaluation under the trace criterion:
`fret_of_intones`.

* After cutting up the label set into winning regions, the plaque
  integrals of the adjoint pairing boil down to the same sum as the
  sector charges obtained by `Traces`. One tests on sufficiently
  fine chips for this, so the winning regions are explicit shifts
  flooded to the integral subgroup, with known volume ratio.
* Use the WT state to extend from homogeneous generators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space Filter

variable {R : Roster} {S : Shape R}

open _root_.Topology in
lemma Setting.wtRep_lc (D : Setting R) (w) :
    IsLocallyConstant (fun j => D.wtRep j w) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun j => ?_
  have cd : Continuous R.wtDiag := continuous_pi fun _ => continuous_id
  have t : Tendsto (fun i => R.wtDiag (j⁻¹ * i)) (𝓝 j) (𝓝 1) := by
    rw [← map_one R.wtDiag, ← inv_mul_cancel j]
    exact (cd.comp (continuous_const.mul continuous_id)).tendsto j
  filter_upwards [t.eventually (D.plaques.weights_smooth w.property)] with i hi
  have h : D.wtRep (j⁻¹ * i) w = w := Subtype.ext hi
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    using congrArg (D.wtRep j) h

namespace Amber

variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E]
  (D : Setting R) {w : List (Step R.n R.E)} (m : Corr R.p R.k w [])

/-- Read a state through the transpose incidence. -/
def pluck : MarkCH D.wtRep w →ₗ[ℂ] D.plaques.weights :=
  MarkCH.echo D.wtRep ∘ₗ MarkCH.act D.wtRep m

variable [MarkProper R.p R.k R.n R.E] [ChowPointAPI R.k]

section Pluck
variable [PostmarkAPI R.p R.k R.n R.E] [Orientation R.k] [CycleAPI R.k] [FlatBasic R.k]
    [J.Valid R.p R.k R.n R.σ]

lemma pluck_inject {a : ℕ} (x : Op (bounded R.p R.k R.σ w a).toPt) (u)
    (f : D.plaques.weights →ₗ[ℂ] ℂ)
    (hf : ∀ j ∈ J.unit .., ∀ y, f (D.wtRep j y) = f y)
    [Fintype (Postmark R.p R.k R.n R.σ a)]
    (j : Postmark R.p R.k R.n R.σ a → R.J)
    (hj : ∀ z, Postmark.Seal z (j z)) :
    f (pluck D m (MarkCH.inject D.wtRep x u)) =
      ∑ z, (Postmark.weight z (bounded.act m x) : ℂ) * f (D.wtRep (j z)⁻¹ u) := by
  rw [pluck, LinearMap.comp_apply, MarkCH.act_inject,
    ← MarkCH.hecke_std _ f hf, MarkCH.std_echo _ D.wtRep_lc,
    MarkCH.hecke_inject _ _ _ _ _ j hj]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Rat.smul_def]

end Pluck

variable [CycleAPI R.k] [MarkGrade R.p R.k R.n R.E]

lemma pluck_zero {i j : ℤ} (g : m.HasDegree j) (hi : i ≠ j)
    {z} (hz : z ∈ MarkCH.grade D.wtRep w i) : pluck D m z = 0 := by
  have hg := MarkCH.act_grade D.wtRep g hz
  rw [MarkCH.grade_bot _ (by rw [wordDim_nil]; omega), Submodule.mem_bot] at hg
  rw [pluck, LinearMap.comp_apply, hg, map_zero]

variable {σ : Type} [Finite σ] [WTProgram R] {A : Ordnance S} {d : Dial S σ}

lemma wt_ext {i : R.I} {j : ℕ} {e}
    (hs : WTProgram.State A d i j e)
    {μ} (hm : (A.alcove d).Trusted μ)
    {t : Corr R.p R.k (S.profile i).word []}
    (g : t.HasDegree ((wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ) - j))
    (κ : ℂ) (f : A.D.plaques.weights →ₗ[ℂ] ℂ)
    (h : ∀ (q : ℕ), q + ∑ u, e u = j →
      ∀ (a : ℕ) (x : Op (bounded R.p R.k R.σ (S.profile i).word a).toPt),
      x.HasDegree ((q : ℤ) - wordDim (S.profile i).word) → ∀ u,
      WTProgram.run A d i j e μ (MarkCH.inject _ x u) =
        κ * f (pluck A.D t (MarkCH.inject _ x u))) (z) :
    WTProgram.run A d i j e μ z = κ * f (pluck A.D t z) := by
  let T := κ • (f ∘ₗ pluck A.D t)
  change _ = T z
  refine LinearMap.congr_fun (MarkCH.inject_ext _ ?_) z
  intro a x u
  rw [← ofCH_eval_pt x]
  generalize x.eval _ = y
  induction y using (CycleAPI.split (bounded R.p R.k R.σ (S.profile i).word a)).inductionOn with
  | add => simp_all only [map_add, LinearMap.add_apply]
  | homog d' y hy =>
    have hz := MarkCH.inject_grade A.D.wtRep (ofCH_degree hy) u
    rw [neg_neg] at hz
    by_cases hi : d' = (wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ) - j
    · by_cases hj : ∑ u, e u ≤ j
      · let q := j - ∑ u, e u
        apply h q (by omega)
        rw [show (q : ℤ) - wordDim (S.profile i).word = -d' by omega]
        exact ofCH_degree hy
      · rw [MarkCH.grade_bot _ (Or.inr (by omega)), Submodule.mem_bot] at hz
        rw [hz,map_zero,map_zero]
    · change _ = κ * f (pluck A.D t _)
      rw [hs.grade hi hz hm, pluck_zero _ _ g hi hz, map_zero, mul_zero]

end Amber
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Set Plaques MulOpposite
namespace Setting

open Topology.Langlands

variable {R : Roster} {D : Setting R} {a : ℕ}
    (i : R.I)
    [PostmarkAPI R.p R.k R.n R.E] [Subsingleton R.I] [R.Valid]
include i
variable {ν : D.Trace} (hν : D.Balanced ν) {A} (hA : D.Coin A)

omit i [Subsingleton R.I] [R.Valid] [PostmarkAPI R.p R.k R.n R.E] in
lemma mean_area {b} (hb : b ∈ D.plaques.small) (hA : D.Coin A) :
    ν.mean hν A (D.plaques.chip hb) = ν.amount (A ∩ D.plaques.extend b) := by
  have cl := D.plaques.clopen_extend (D.plaques.sub hb)
  rw [Trace.mean_chip _ _ hb hA.clopen cl (D.plaques.diagram_preimage_extend _),
    ν.amount_eq (hA.clopen.inter cl)]
  · rfl
  · exact D.plaques.sub hb

include hA

omit i [Subsingleton R.I] [PostmarkAPI R.p R.k R.n R.E] in
lemma mean_flood {V} (co : IsCO V) (le : V ≤ R.JBox)
    {b} (hb : D.plaques.Coin V R.JBox b) :
    ν.mean hν A (D.plaques.chip hb.small) =
      (R.Haar.real V : ℂ) * ν.amount (A ∩ D.plaques.extend (flood R.JBox b)) := by
  obtain ⟨c,hc,ratio⟩ := flood_act_sum R.Haar R.JBox_co co le hb
  have one : (c : ℂ) * R.Haar.real V = 1 := by
    exact_mod_cast hc.symm.trans (by simp [MeasureTheory.measureReal_def,R.haar_JBox])
  have rat := ratio (ν.mean hν A).toLinearMap
    (fun j hj => ν.mean_invariant hν hA.clopen j (hA.fixed _ hj) _)
  change ν.mean hν A _ = _ * ν.mean hν A _ at rat
  rw [mean_area _ _ hA] at rat
  rw [rat, ← mul_assoc,mul_comm _ (c : ℂ),one,one_mul]

lemma win_mean {U : Subgroup R.JAll} {O}
    (F : R.Framed a U O) {V} (co : IsCO V) (le : V ≤ U)
    {b} (hb : D.plaques.Coin V O b) {z : R.Seal a} {j} (h : z.Seal j) :
    ν.mean hν A (D.wtRep j⁻¹ (D.plaques.chip hb.small)) =
      (R.Haar.real V : ℂ) * ν.amount (A ∩ D.win (R.pitch j) b z) := by
  obtain ⟨e,c⟩ := win_coin i F le hb h
  change ν.mean hν A (D.plaques.rep (R.wtDiag j⁻¹) _) = _
  rw [win_at_extend i _ h,map_inv,rep_chip]
  have q := mean_flood hν hA (WT.oldLevel_co _ co) e c
  rwa [WT.oldLevel_vol] at q

end Setting

namespace Ordnance.Offer

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {C : A.ChartBook σ} {w : A.Offer σ} {μ : C.Stamp}
    {ν : A.D.Trace} (hν : A.D.Balanced ν) {U : Set A.D.Stone}
    {a : ℕ} [Fintype (R.Seal a)]

/-- If each sector's price is computed via the matching plaques,
the linear receipt sums to the corresponding trace through postmarks. -/
lemma Receipt.tally [R.Valid] [Subsingleton R.I] [PostmarkAPI R.p R.k R.n R.E] (i : R.I)
    (coin : A.D.Coin U)
    {f} (recp : w.Receipt μ f)
    (val : w.Valid C) (trusted : C.Trusted μ)
    (test : AfterFine A.D w.CanTest)
    (frame : R.Framed a w.U w.O)
    (coef : R.Seal a → ℂ)
    (sector : ∀ δ b, A.D.plaques.Coin w.U w.O b →
      (w.leaf δ b).price μ = ∑ z, coef z * ν.amount (U ∩ A.D.win δ b z))
    (j : R.Seal a → R.J) (hj : ∀ z, Postmark.Seal z (j z)) (x) :
    f x = ∑ z, coef z * ν.mean hν U (A.D.wtRep (j z)⁻¹ x) := by
  let T := ∑ z, coef z • (ν.mean hν U).comp (A.D.plaques.chipAct (R.wtDiag (j z)⁻¹))
  have T_eq y : T y = ∑ z, coef z * ν.mean hν U (A.D.wtRep (j z)⁻¹ y) := by
    simp [T]
    rfl
  rw [← T_eq]
  suffices f = T by rw [this]

  refine test.ext ?_
  intro V co b probe hb
  let s := w.sectors ∪ Finset.univ.image (fun z => R.pitch (j z))
  have flooded := probe.2.pay val.patrol val.co probe.1
  have member (z) : R.pitch (j z) ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun z => R.pitch (j z)) (Finset.mem_univ z))
  have leaf (δ) : (w.test δ b).price μ = ∑ z, coef z * ν.amount (U ∩ A.D.win δ b z) := by
    simp only [Offer.test, sector δ _ flooded, Setting.win_flood i frame val.co.isCompact]
  rw [T_eq,recp.read val trusted co probe (s:=s) (Finset.subset_union_left)]
  simp_rw [leaf]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single_of_mem _ (member z)]
  · rw [Setting.win_mean i hν coin frame co probe.1 probe.2 (hj z),mul_left_comm]
  · intro δ _ ne
    rw [Setting.win_empty _ (hj z) (Ne.symm ne),inter_empty,ν.amount_eq isClopen_empty]
    have z0 : LocallyConstant.charFn ℝ (isClopen_empty (X:=A.D.Stone)) = 0 := by
      ext; simp [LocallyConstant.coe_charFn]
    rw [z0]
    simp

end Ordnance.Offer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter Ordnance

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {A : Ordnance S} {d : Dial S σ}

def Ordnance.Verse.Sings (v : A.Verse d) (j : ℕ) (y : σ → ℝ) :=
  ∃ t : RateTag, t.j = j ∧ ∃ b, v.rates t b y

namespace Brocade

variable {m : Brocade S} {c : m.Seal A.D}
    {u : S.Panel → σ → ℝ} {y : σ → ℝ}
    {j : ℕ} {p : Regalia S.Panel}
    {ν : A.D.Trace} {U} {μ} {B}
    (τ : m.Traces A d c j p u y ν U μ B)

include τ

lemma Traces.on_song [NeBot (atTop : Filter A.Rig)] {v : A.Verse d} (sings : v.Sings j y)
    {V} (coin : A.D.Coin V) (sub : V ⊆ U)
    {r} (h : ∀ n, m.Song c n u V p False r v) :
    v.value (μ V) = B * ν.amount V * r ∧
    ∀ W, A.D.Coin W → V ∪ W ⊆ U → Disjoint V W →
      v.value (μ (V ∪ W)) = v.value (μ V) + v.value (μ W) := by
  choose g hg rep price paid using fun n => (h n).exists_award
  obtain ⟨t,hj,b,hb⟩ := sings
  let a : A.Anthem d y j := {
    award := g
    valid := hg
    uniform := ⟨t,hj,b,fun n => (paid n).cost hb⟩
    steady := fun k n => ((paid n).read _ k).trans ((paid 1).read _ k).symm
  }
  have e {X} (hc : A.D.Coin X) (le : X ⊆ U) : a.inspect (μ X) = v.value (μ X) :=
    (paid 1).read _ (τ.trusted hc le)
  constructor
  · rw [← e coin sub,ν.amount_eq coin.clopen]
    exact τ.law coin sub a r price (fun n => (rep n).win)
  · intro W hw le disj
    have hc : A.D.Coin (V ∪ W) := ⟨coin.clopen.union hw.clopen,fun j hj => by
      rw [Set.preimage_union,coin.fixed j hj,hw.fixed j hj]⟩
    rw [← e hc le, ← e coin sub, ← e hw (Set.union_subset_iff.mp le).2]
    exact τ.add coin hw le disj a

variable [NeBot (atTop : Filter A.Rig)]

lemma Traces.on_partition (tr : ∀ n, m.Trade A c n)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (T : ι → Set A.D.Stone)
    (coin : ∀ z, A.D.Coin (T z))
    (disj : Pairwise (fun z w => Disjoint (T z) (T w)))
    (cover : ∀ x, ∃ z, x ∈ T z)
    (v : A.Verse d) (sings : v.Sings j y)
    (r : ι → ℚ)
    (hs : ∀ z n, m.Song c n u (T z) p False (r z) v) :
    v.value (μ U) = ∑ z, B * ν.amount (U ∩ T z) * r z := by
  classical
  let region (s : Finset ι) := ⋃ z ∈ s, U ∩ T z
  have sub s : region s ⊆ U := Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
  have full : region Finset.univ = U := Set.Subset.antisymm (sub _) fun x hx => by
    obtain ⟨z,hz⟩ := cover x
    exact Set.mem_iUnion₂_of_mem (Finset.mem_univ z) ⟨hx,hz⟩
  suffices ∀ s, A.D.Coin (region s) ∧
      v.value (μ (region s)) = ∑ z ∈ s, B * ν.amount (U ∩ T z) * r z from
    (congrArg (fun X => v.value (μ X)) full.symm).trans (this _).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have c₀ : A.D.Coin ∅ := ⟨isClopen_empty,fun _ _ => rfl⟩
    obtain ⟨z⟩ := (inferInstance : Nonempty ι)
    have h := (τ.on_song sings c₀ (Set.empty_subset U)
      (fun n => (hs z n).restrict (tr n) c₀ (Set.empty_subset _))).2 ∅ c₀ (by simp) (by simp)
    rw [Set.union_empty] at h
    rw [show region ∅ = ∅ by simp [region],Finset.sum_empty]
    exact ⟨c₀,add_left_cancel (h.symm.trans (add_zero _).symm)⟩
  | @insert z s ne ih =>
    have cz : A.D.Coin (U ∩ T z) := ⟨τ.coin.clopen.inter (coin z).clopen,fun j hj => by
      rw [Set.preimage_inter,τ.coin.fixed j hj,(coin z).fixed j hj]⟩
    obtain ⟨e,add⟩ := τ.on_song sings cz Set.inter_subset_left
      (fun n => (hs z n).restrict (tr n) cz Set.inter_subset_right)
    have D : Disjoint (U ∩ T z) (region s) := by
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp hy
      exact Set.disjoint_left.mp (disj (show z ≠ w by rintro rfl; contradiction)) hx.2 hw'.2
    rw [show region (insert z s) = U ∩ T z ∪ region s by simp [region],
      add _ ih.1 (Set.union_subset Set.inter_subset_left (sub _)) D, e, ih.2, Finset.sum_insert ne]
    exact ⟨⟨cz.clopen.union ih.1.clopen,fun j hj => by
      rw [Set.preimage_union,cz.fixed j hj,ih.1.fixed j hj]⟩,rfl⟩

end Brocade

namespace Ordnance

variable (d)

lemma Offer.Issued.sings {w : A.Offer σ} {j} (h : w.Issued j)
    (δ b) {y} (pos : (Lab.orthant σ).Pos y) : ((w.leaf δ b).verse d).Sings j y := by
  obtain ⟨t,r,hj,cheap⟩ := h y pos
  exact ⟨_,hj,_,cheap⟩

end Ordnance

open AG AG.Space Lab
open Amber

namespace Brocade

variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    [MarkProper R.p R.k R.n R.E] [ChowPointAPI R.k]
    [CycleAPI R.k] [Orientation R.k]
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}

/-- Receipt protocol for trace of a generating cycle. -/
structure Intones (m : Brocade S) (A : Ordnance S) (d : Dial S σ)
    (c : m.Seal A.D) (p : Regalia S.Panel) (u : S.Panel → σ → ℝ) (period : ℚ)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (t : Corr R.p R.k (S.profile i).word []) {a : ℕ}
    (x : Op (bounded R.p R.k R.σ (S.profile i).word a).toPt)
    (w : A.Offer σ) : Prop where
  honors : WTProgram.Honors A d i j e x w
  issued : w.Issued j
  fine : AfterFine A.D w.CanTest
  framed : R.Framed a w.U w.O
  sing (δ) {b} : A.D.plaques.Coin w.U w.O b → ∀ z : Option (R.Seal a), ∀ n,
    m.Song c n u (A.D.territory δ b z) p False
      (z.elim 0 (fun z => z.weight (bounded.act t x)) / period)
      ((w.leaf δ b).verse d)

variable [PostmarkAPI R.p R.k R.n R.E] [FlatBasic R.k]
    [R.Valid] [Subsingleton R.I] [NeBot (atTop : Filter A.Rig)]
    {m : Brocade S} {c : m.Seal A.D}
    {p : Regalia S.Panel} {u : S.Panel → σ → ℝ} {period : ℚ}

lemma Intones.identity
    {t : Corr R.p R.k (S.profile i).word []} {a : ℕ}
    {x : Op (bounded R.p R.k R.σ (S.profile i).word a).toPt}
    {w} (h : m.Intones A d c p u period i j e t x w)
    (tr : ∀ n, m.Trade A c n) (ne : period ≠ 0)
    {y} (pos : (orthant σ).Pos y) {ν} (hν : A.D.Balanced ν)
    {U μ κ} (τ : m.Traces A d c j p u y ν U μ (κ * period)) (z) :
    WTProgram.run A d i j e (μ U) (MarkCH.inject _ x z) =
      κ * ν.mean hν U (pluck A.D t (MarkCH.inject _ x z)) := by
  have finite : Finite (R.Seal a) := PostmarkAPI.finite _ _
  let := Fintype.ofFinite (R.Seal a)
  have trusted := τ.trusted τ.coin (Set.Subset.refl ..)
  obtain ⟨f,hf,eq⟩ := h.honors.2 _ trusted
  choose lift hl using fun z : R.Seal a => PostmarkAPI.exists_seal z
  have inv j (hj : j ∈ J.unit ..) (y) :
      ν.mean hν U (A.D.wtRep j y) = ν.mean hν U y :=
    ν.mean_invariant hν τ.coin.clopen _ (τ.coin.fixed _ (R.wtDiag_unit hj)) _
  have decomp := pluck_inject A.D t x z (ν.mean hν U).toLinearMap inv lift hl
  change ν.mean hν U _ = ∑ z : R.Seal a, _ * ν.mean hν U _ at decomp
  let coef := fun z : R.Seal a => κ * z.weight (bounded.act t x)
  rw [decomp, Finset.mul_sum, eq, hf.tally hν i τ.coin h.honors.1 trusted h.fine h.framed
    coef _ lift hl]
  · simp only [coef,mul_assoc]
  · intro δ b coin
    have bill := τ.on_partition tr
      (ι := Option (R.Seal a)) (A.D.territory δ b)
      (Setting.territory_coin i δ coin.small)
      (Setting.territory_disjoint i h.framed δ coin)
      (Setting.territory_cover _ _ _ _)
      _ (h.issued.sings d δ b pos)
      (fun z => z.elim 0 (fun z => z.weight (bounded.act t x)) / period)
      (h.sing δ coin)
    refine bill.trans ?_
    rw [Fintype.sum_option]
    simp only [Option.elim,zero_div,Rat.cast_zero,mul_zero,zero_add]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Setting.territory,coef,Rat.cast_div]
    have nz : (period : ℂ) ≠ 0 := by exact_mod_cast ne
    field_simp

theorem fret_of_intones [MarkGrade R.p R.k R.n R.E]
    [ChainOrientation R.p R.k R.n R.E]
    (tr : ∀ n, m.Trade A c n) (ne : period ≠ 0)
    (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word)
    (st : ∀ e, e ≤ (S.profile i).dim → WTProgram.State A d i j e)
    (gr : ∀ e, e ≤ (S.profile i).dim →
      (made ((S.profile i).dim - e)).transpose.HasDegree
        ((wordDim (S.profile i).word : ℤ) + (∑ t, e t : ℕ) - j))
    (h : ∀ u, d.Lifts u → ∀ e, e ≤ (S.profile i).dim → ∀ q : ℕ, q + ∑ t, e t = j →
      ∀ a : ℕ, ∀ x : Op (bounded R.p R.k R.σ (S.profile i).word a).toPt,
      x.HasDegree ((q : ℤ) - wordDim (S.profile i).word) → ∃ w,
        m.Intones A d c p u period i j e (made ((S.profile i).dim - e)).transpose x w) :
    m.Fret A d c j p i made period := by
  intro u hu y hy ν hν U μ κ τ e he α
  have trusted := τ.trusted τ.coin (Set.Subset.refl ..)
  refine wt_ext (st e he) trusted (gr e he) κ (ν.mean hν U).toLinearMap ?_ α
  intro q hq a x hx z
  obtain ⟨w,hw⟩ := h u hu e he q hq a x hx
  exact hw.identity tr ne hy hν τ z

end Brocade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
