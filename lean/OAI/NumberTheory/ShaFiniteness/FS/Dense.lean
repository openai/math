module

public import OAI.NumberTheory.ShaFiniteness.FS.Core
public import OAI.NumberTheory.ShaFiniteness.FS.Board
public import OAI.NumberTheory.ShaFiniteness.Tape.Regular

/-!
# Dense tie criterion

View similarities extend to the metric closure. Kernel lengths
persist by continuity in histories. For optimizer assertions we
approximate first at regular delays, then from the right.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Stage
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script}

variable [TapeTheory]
namespace Square

variable {S : Square D} {Good : S.tape.Cut → Prop}
  {view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut}

open Topology Filter

namespace Core
variable (H : S.Core Good view)


def widen (_ : S.Core Good view) (s) (X) :=
  (Filter.map (view s) (𝓝[{X | Good X}] X)).lim

include H

theorem tendsto_widen (s) {F : ℕ → S.tape.Cut} {X}
    (h : ∀ i, Good (F i)) (k : Tendsto F atTop (𝓝 X)) :
    Tendsto (fun i => view s (F i)) atTop (𝓝 (H.widen s X)) := by
  have hn : Tendsto F atTop (𝓝[{X | Good X}] X) :=
    tendsto_nhdsWithin_iff.mpr ⟨k,Eventually.of_forall h⟩
  have := hn.neBot
  exact Tendsto.comp ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
    (H.lipschitzOn s).uniformContinuousOn inf_le_right).le_nhds_lim hn

theorem widen_eq (s) {X} (h : Good X) : H.widen s X = view s X :=
  tendsto_nhds_unique (H.tendsto_widen s (fun _ => h) tendsto_const_nhds) tendsto_const_nhds

theorem wideCore :
    S.Core (fun X => X ∈ closure {Y | Good Y}) H.widen where
  adm := fun h => closure_minimal (fun _ => H.adm) S.tape.isClosed_adm h
  bot := subset_closure H.bot
  top := subset_closure H.top
  grade hx hy T h := by
    obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨G,hG,kG⟩ := mem_closure_iff_seq_limit.mp hy
    have k i := H.grade (hF i) (hG i) h
    exact ⟨mem_closure_iff_seq_limit.mpr ⟨_, fun i => (k i).1,
      kF.inf_nhds (((S.tape.act T).continuous_comap.tendsto _).comp kG)⟩,
      mem_closure_iff_seq_limit.mpr ⟨_,fun i => (k i).2,
      (((S.tape.act T).continuous_map.tendsto _).comp kF).sup_nhds kG⟩⟩
  show_grade s _ _ hx hy T h := by
    obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨G,hG,kG⟩ := mem_closure_iff_seq_limit.mp hy
    have k i := H.grade (hF i) (hG i) h
    have e i := H.show_grade s (hF i) (hG i) h
    have fx := H.tendsto_widen s hF kF
    have gy := H.tendsto_widen s hG kG
    constructor
    · exact tendsto_nhds_unique_of_eventuallyEq (H.tendsto_widen s (fun i => (k i).1)
        (kF.inf_nhds (((S.tape.act T).continuous_comap.tendsto _).comp kG)))
        (fx.inf_nhds ((((S.slot s).vert T).continuous_comap.tendsto _).comp gy))
        (Eventually.of_forall fun i => (e i).1)
    · exact tendsto_nhds_unique_of_eventuallyEq (H.tendsto_widen s (fun i => (k i).2)
        ((((S.tape.act T).continuous_map.tendsto _).comp kF).sup_nhds kG))
        (((((S.slot s).vert T).continuous_map.tendsto _).comp fx).sup_nhds gy)
        (Eventually.of_forall fun i => (e i).2)
  split s _ hx := by
    obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp hx
    exact (S.slot s).closed_split.mem_of_tendsto (H.tendsto_widen s hF kF)
      (Eventually.of_forall fun i => H.split s (hF i))
  len_branch s σ _ hx := by
    obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp hx
    exact tendsto_nhds_unique_of_eventuallyEq
      ((((S.slot s).continuous_branch σ).tendsto _).comp (H.tendsto_widen s hF kF)).len
      (kF.len.const_mul _) (Eventually.of_forall fun i => H.len_branch s σ (hF i))
  cal_branch s σ _ hx := by
    obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp hx
    exact (S.slot s).closed_cal.mem_of_tendsto
      ((((S.slot s).continuous_branch σ).tendsto _).comp (H.tendsto_widen s hF kF))
      (Eventually.of_forall fun i => H.cal_branch s σ (hF i))

end Core


namespace Dense

variable (H : S.Dense Good view)
include H

private theorem regular {B : S.tape.Hist} (ha : B.Active)
    (hb : B.On fun X => X ∈ closure {Y | Good Y})
    {w} (hw : 0 ≤ w) (hr : S.tape.Regular B w) :
    S.tape.hn B w ∈ closure {Y | Good Y} ∧
      ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ H.widen s (S.tape.hn B w) := by
  obtain ⟨f,hf,kf⟩ := S.tape.exists_approx (fun _ => H.adm) hb
  choose F hF kF e using fun i =>
    H.hits ((History.at_instCut ..).mpr ha) (kf i) w hw
  have k := hf.tendsto_opt hr (Eventually.of_forall kF)
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨F,hF,k⟩, fun s => ?_⟩
  exact le_of_tendsto_of_tendsto'
    (((S.ev s w).continuous_map.tendsto _).comp (hf.tendsto_sol w))
    (H.tendsto_widen s hF k) (fun i => e i s)


private theorem all_delays {B : S.tape.Hist} (ha : B.Active)
    (hb : B.On fun X => X ∈ closure {Y | Good Y}) (w) :
    S.tape.hn B w ∈ closure {Y | Good Y} ∧
      ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ H.widen s (S.tape.hn B w) := by
  rcases lt_or_ge w 0 with hw | hw
  · rw [S.tape.hn_bot B hw,S.bot_V hw.le (S.tape.sol B w)]
    exact ⟨subset_closure H.bot,by simp⟩
  obtain ⟨v,hv,kv,hr⟩ := S.tape.exists_regular_chain B w
  have h i := H.regular ha hb (hw.trans (kv i).le) (hr i)
  have k := (S.tape.hn_right B w).comp hv
  have hx := isClosed_closure.mem_of_tendsto k (Eventually.of_forall fun i => (h i).1)
  refine ⟨hx,fun s => ge_of_tendsto ((H.wideCore.continuousOn s _ hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨k,Eventually.of_forall fun i => (h i).1⟩)) ?_⟩
  refine Eventually.of_forall fun i => le_trans ?_ ((h i).2 s)
  rw [← S.ev_send_one s (kv i).le, Obj.Hom.comp_map]
  exact (S.ev s _).map_mono ((S.tape.module_sol B).one (kv i).le)


theorem tie : S.Tie (fun X => X ∈ closure {Y | Good Y}) H.widen where
  toCore := H.wideCore
  ev_kernel ha hb s w := by
    obtain ⟨f,hf,kf⟩ := S.tape.exists_approx (fun _ => H.adm) hb
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hf.tendsto_sol w).inf_nhds tendsto_const_nhds).len (hf.tendsto_sol _).len
      (Eventually.of_forall fun i => H.ev_kernel ((History.at_instCut ..).mpr ha) (kf i) s w)
  closed := isClosed_closure
  dense := fun h => by
    refine closure_mono ?_ h
    exact fun _ k => ⟨subset_closure k,H.small k⟩
  good_hn ha hb w := (H.all_delays ha hb w).1
  ev_le ha hb s w := (H.all_delays ha hb w).2 s

@[implicit_reducible]
def fold : FS D where
  toSquare := S
  Good X := X ∈ closure {Y | Good Y}
  view := H.widen
  tie := H.tie

theorem fine {X} (h : Good X) : H.fold.Fine X :=
  ⟨subset_closure h,H.small h⟩

theorem view_eq (s) {X} (h : Good X) : H.fold.view s X = view s X :=
  H.widen_eq s h

end Dense
end Square
end OAI.NumberTheory.ShaFiniteness
