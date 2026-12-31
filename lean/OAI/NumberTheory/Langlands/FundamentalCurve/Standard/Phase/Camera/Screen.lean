module

public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Meter.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Camera
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Mint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Thin
public import OAI.NumberTheory.Langlands.Meter.Proj

/-!
# Rank closure in joint displays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open Filter _root_.MeasureTheory Set MeasurableSpace ArithmeticIntersections Arith Tower
open scoped _root_.Topology Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CoreScores]
variable {X : T.high.H.Bundle} {w : B.pool.Word}

namespace Camera

open MeasureTheory.Langlands

variable (A : Camera T.high X w)
variable {S : Type} [MeasurableSpace S] (m : Langlands.Meter X.Cut S)

def shot (e) := A.see (m.proj e)

lemma shot_empty : A.shot m ∅ = 0 := by rw [shot,m.proj_empty,A.see_zero]
lemma shot_univ : A.shot m univ = 1 := by rw [shot,m.proj_univ,A.see_aid]

variable {e f : Set S}

lemma shot_compl (h : MeasurableSet e) :
    A.shot m eᶜ = 1 - A.shot m e := by
  rw [shot,m.proj_compl h,A.see_sub,A.see_aid]; rfl

lemma shot_inter (h : MeasurableSet e) (k : MeasurableSet f) :
    A.shot m (e ∩ f) = A.shot m e * A.shot m f := by
  rw [inter_comm,shot,m.proj_inter k h,A.see_seq]; rfl

lemma shot_sub (h : MeasurableSet e) (k : MeasurableSet f) (s : f ⊆ e) :
    A.shot m (e \ f) = A.shot m e - A.shot m f := by
  rw [show e \ f = e ∩ fᶜ from rfl, shot_inter _ _ h k.compl,shot_compl _ _ k,mul_sub,mul_one,
    ← shot_inter _ _ h k,inter_eq_self_of_subset_right s]

lemma shot_lim {u : ℕ → Set S} (h : ∀ i, MeasurableSet (u i)) (s : Monotone u) :
    Tendsto (fun i => T.high.score.rank (A.shot m (u i) - A.shot m (⋃ i, u i))) atTop (𝓝 0) := by
  let v := ⋃ i, u i
  let c := (T.high.wires.size w.baseObj)⁻¹
  have a : Tendsto (fun i => m.measure.real (u i)) atTop (𝓝 (m.measure.real v)) :=
    (ENNReal.tendsto_toReal (measure_ne_top m.measure v)).comp (tendsto_measure_iUnion_atTop s)
  have b := ((tendsto_const_nhds (x := m.measure.real v)).sub a).mul_const c
  rw [sub_self,zero_mul] at b
  refine b.congr fun i => ?_
  have l : MeasurableSet v := .iUnion h
  have t : u i ⊆ v := subset_iUnion u i
  change _ = T.high.score.rank (A.shot m (u i) - A.shot m v)
  rw [← measureReal_sdiff t (h i),← neg_sub,T.high.score.rank_neg,← A.shot_sub m l (h i) t,
    shot,A.see_rank,m.measureReal_apply (l.diff (h i)),Sb.rk_bot,sub_zero,← m.proj_range]
  rfl

lemma shot_union (h : MeasurableSet e) (k : MeasurableSet f) (d : Disjoint e f) :
    A.shot m (e ∪ f) = A.shot m e + A.shot m f := by
  rw [shot,m.proj_union h k,disjoint_iff_inter_eq_empty.mp d,m.proj_empty,sub_zero,A.see_add]
  rfl

variable {r : B.model.R → B.model.R → Prop}

/-- Extend a closed additive relation on a pair of displays of the same
word. -/
lemma screen (p : Langlands.Meter X.Cut S) (l : Receives T r)
    {C} (g : generateFrom C = (‹MeasurableSpace S›)) (i : IsPiSystem C)
    (one : univ ∈ C)
    (base : ∀ e ∈ C, r (A.shot m e) (A.shot p e))
    (h : MeasurableSet e) :
    r (A.shot m e) (A.shot p e) := by
  have o : r 1 1 := by simpa only [shot_univ] using base _ one
  have z : r 0 0 := by simpa using l.sub o o
  induction e,h using induction_on_inter g.symm i with
  | empty => rw [shot_empty,shot_empty]; exact z
  | basic e a => exact base e a
  | compl e a b => rw [shot_compl _ _ a, shot_compl _ _ a]; exact l.sub o b
  | iUnion f d a b =>
    rw [← iUnion_accumulate]
    have k j : MeasurableSet (accumulate f j) := .iUnion fun i => .iUnion fun _ => a i
    refine l.lim _ _ (fun j => ?_) (A.shot_lim m k monotone_accumulate)
      (A.shot_lim p k monotone_accumulate)
    induction j with
    | zero => simpa using b 0
    | succ j ih =>
      have dis := disjoint_accumulate d (Nat.lt_succ_self j)
      rw [accumulate_succ,A.shot_union m (k _) (a _) dis,A.shot_union p (k _) (a _) dis]
      simpa using l.sub ih (l.sub z (b (j+1)))

omit [∀ L : T.Level, L.CoreScores] [SecondCountableTopology T.K] in
lemma shot_map {H : Type} [MeasurableSpace H] {f : S → H} (mf : Measurable f) {D}
    (h : MeasurableSet D) :
    A.shot (m.map _ mf) D = A.shot m (f ⁻¹' D) :=
  congrArg A.see (m.proj_map mf h)

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] [Meshes]

lemma rectScreen {f g : S → G × G} (mf : Measurable f) (mg : Measurable g)
    (l : Receives T r)
    (base : ∀ E D, HasThinBoundary E → HasThinBoundary D →
      r (A.shot m (f ⁻¹' (E ×ˢ D))) (A.shot m (g ⁻¹' (E ×ˢ D))))
    {U} (h : MeasurableSet U) :
    r (A.shot m (f ⁻¹' U)) (A.shot m (g ⁻¹' U)) := by
  have i : IsPiSystem {e : Set G | HasThinBoundary e} :=
    fun _ a _ b _ => HasThinBoundary.inter a b
  have j : IsCountablySpanning {e : Set G | HasThinBoundary e} :=
    ⟨fun _ => univ,fun _ => HasThinBoundary.univ, by exact iUnion_const _⟩
  rw [← A.shot_map m mf h, ← A.shot_map m mg h]
  refine A.screen _ _ l (generateFrom_eq_prod thin_generates thin_generates j j)
    (i.prod i) ⟨_,HasThinBoundary.univ,_,HasThinBoundary.univ,by simp⟩ ?_ h
  rintro _ ⟨e,he,d,hd,rfl⟩
  have meas := (HasThinBoundary.measurableSet he).prod (HasThinBoundary.measurableSet hd)
  rw [A.shot_map m _ meas,A.shot_map m _ meas]
  exact base _ _ he hd

end Camera
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
