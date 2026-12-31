module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Clock.Tracks.ClockCalendar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.Touch.CrossBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcSpot
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Good.GridBasic
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-! # The intrinsic clock tracks all ports -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open WireSys Grid WinRead

theorem Clock.Tracks.touch {c : T.Clock J} (h : c.Tracks y i)
    (A : T.Atlas) [A.Valid] (z) :
    A.Touch y i z (c.read z) (c.res z) where
  toTangent := h.tangent z
  axis := h.res_axis z
  sound := h.sound A z

theorem Clock.Tracks.shows {c : T.Clock J} (h : c.Tracks y i)
    (A : T.Atlas) [A.Valid] {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w) :
    (A.arc y i).Shows (kappa T.K) w f c.read :=
  Port.shows A h.hi (h.touch A 1).valid.book hf h.scope h.same

private def Best (y i : J) (c : T.Clock J) : Prop :=
  Calendar c.read (T.const y) c.res ∧
  ∀ (A : T.Atlas) [A.Valid] {w : NNReal} {f : Profile T.K}, f.mass ≤ w →
    (A.arc y i).Shows (kappa T.K) w f c.read

omit [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
private theorem near {c : T.Clock J} (h : Best y i c)
    (A : T.Atlas) [A.Valid] (z) {s : ℝ} (hs : 0 ≤ s)
    {V : B.R.N → Type} {L : Type} (t : PPTrial V L X)
    (x : ∀ {Y}, V Y → (T.prod J).pred Y) (a : L → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D ∈ 𝓝 z, ∀ (U : Profile.Cell T.K), (U : Set _) ⊆ D → 0 < U.size →
      let w : NNReal := ⟨(U.layer s).mass, Profile.mass_nonneg _⟩
      |(A.arc y i).count w U s t x (fun k => min s (max (a k) 0)) / U.size -
        (c.read z s).val t x a| ≤ ε := by
  let b k := min s (max (a k) 0)
  have ct : Continuous fun z => (c.read z s).val t x b :=
    (h.1.continuous_val t).comp (continuous_id'.prodMk (continuous_const (y := (s,@x,b))))
  have eq : (c.read z s).val t x a = (c.read z s).val t x b := by
    unfold val WinRead.trial
    congr 2
    funext Y k
    exact ((h.1.lines z).good s).mark_eq_of_clip (by
      rw [max_eq_left hs, max_eq_left (show 0 ≤ b k from le_min hs (le_max_right ..)),
          min_eq_right (show b k ≤ s from min_le_left ..)])
  obtain ⟨D,hD,k⟩ := Arc.count_local (μ := kappa T.K) (.of_forall fun z => (h.1.lines z).good 0)
    t x b (fun _ => ⟨le_min hs (le_max_right ..),min_le_left ..⟩)
    (.of_forall fun _ => Set.mem_univ _) (ct.continuousWithinAt (x := z)) (A.arc y i) he
  refine ⟨D,hD, fun U sub m => ?_⟩
  intro w
  rw [eq]
  apply k U w sub U.measurableSet_coe m
  have shape : Arc.spot U s = (U.layer s).toFun := by
    rw [Arc.spot, U.coe_layer, max_eq_left hs]
  rw [shape]
  exact h.2 A le_rfl

private theorem agree {c c' : T.Clock J} (h : Best y i c) (h' : Best y i c') (z s) :
    (c.read z s).Same (c'.read z s) := by
  intro V L X t x a
  rcases le_total s 0 with hs|hs
  · have nil {q : T.Clock J} (k : Best y i q) : (q.read z s).val t x a = 0 :=
      le_antisymm (((k.1.lines z).good s).val_le t x a |>.trans (by rw [max_eq_right hs, zero_mul]))
        ((q.read z s).val_nonneg ..)
    rw [nil h,nil h']
  by_contra ne
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  have he := div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) (show (0:ℝ) < 3 by positivity)
  obtain ⟨D,m,k⟩ := near h A z hs t x a he
  obtain ⟨D',m',k'⟩ := near h' A z hs t x a he
  obtain ⟨U,_,_,hu,pos⟩ := Profile.Cell.exists_mem (inter_mem m m')
  specialize k U (fun _ e => (hu (subset_closure e)).1) pos
  specialize k' U (fun _ e => (hu (subset_closure e)).2) pos
  dsimp only at k k'
  rw [abs_sub_comm] at k
  have l := (abs_sub_le ..).trans (add_le_add k k')
  linarith only [l,he]

theorem clock_tracks [Clock.Tracks.Excesses] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] (hi : i ≠ y) :
    (T.clock y i).Tracks y i := by
  obtain ⟨c,h⟩ := T.exists_tracks hi
  have good : Best y i c := ⟨h.calendar, fun A _ => h.shows A⟩
  have k : Best y i (T.clock y i) := Classical.epsilon_spec ⟨c,good⟩
  exact ⟨hi, fun P ζ s => Same.trans (agree k good _ s) (h.same P ζ s),
    k.1.lines, k.1.tangent⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
