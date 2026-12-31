module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Views
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
public import OAI.NumberTheory.Langlands.GradingRoll

import OAI.NumberTheory.Langlands.LaneAction

/-!
# Marker realization bridge

Assembly of marker flags along lanes shows, in a panel session,
as layout evaluation of book points, when levels are represented
by signal marks. Similarly, independent gates on assembled
flags correspond to session turns.

These identities on actual flags in a session are useful because the
isometric show preserves the geometry of the active-window cone,
while in the larger cone one can use layout tricks such as refinement.
-/

public noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands

namespace CutSeq.Ray.Sound

private theorem cut_carries {I : Type} {U : UFrame I} {X : CutSeq U}
    {r : Ray X X} (h : r.Sound) {x y : X.Flags} {a b}
    (ha : X.Cuts a x) (hb : X.Cuts b y)
    (he : ∀ t,
      X.lim (fun i => r.atIndex i (a i t)) = X.lim (fun i => b i t)) : r x = y := by
  have hc : X.Cuts b (r x) := by
    constructor
    · intro t
      rw [Score.gt, ← he, ← h.cut_lim]
      exact iSup₂_le (fun s hs => (h.ge x s).trans_le
        (h.monotone ((x.ge_le_gt hs).trans (ha.lower t))))
    · intro t
      rw [← he, ← h.cut_lim, h.ge]
      exact h.monotone (ha.upper t)
  exact hc.unique hb

private theorem lim_of_back_forth {I : Type} {U : UFrame I} {X : CutSeq U}
    {r s : Ray X X} (h : r.Sound) (g : s.Sound) {a b : X.Sec}
    (he : ∀ᶠ i in U.f, b i ≤ r.atIndex i (a i) ∧ a i ≤ s.atIndex i (b i)) :
    X.lim (fun i => r.atIndex i (a i)) = X.lim b := by
  symm
  refine eq_of_le_of_rk_ge (X.lim.mono (he.mono fun _ hi => hi.1)) ?_
  rw [← h.cut_lim, h.rk, ← g.rk (X.lim b), g.cut_lim]
  exact rk_mono (X.lim.mono (he.mono fun _ hi => hi.2))

end CutSeq.Ray.Sound

namespace WeightMonodromy.Sight.Views

variable {I : Type} {U : UFrame I} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
variable {X S : GradeSeq.{0,0} U} {G : I → Type} {H : I → ℝ}
variable {P : Panel.Session U Ω} {M : ∀ i, Signals (Ω i) (X.sys i)}
variable {L : LensSeq X S G H} {w : I → PosReal} (V : Views P M L w)

theorem show_plain [Panel.Session.API] [Panel.BookAPI]
    {f : (X.win w).Flags} {z} (hz : P.Mild z)
    {c} (hc : (X.win w).Cuts c f)
    (hm : ∀ t, ∀ᶠ i in U.f, (M i).mark (z i) t (w i) (c i t)) :
    V.showFlag (L.plain.copyFlag w f) = P.book z := by
  apply (hc.map (L.plain.copyMap w)).map_eq V.showMap
    (CutSeq.Rep.cuts (P.spec.rep_book hz))
  intro t
  apply V.showMap.map_lim_of_eq
  filter_upwards [hm t] with i hi
  exact ((V.view i).slice hi).trans (Panel.ge_book ..).symm

theorem gate_plain [Panel.Session.Moves]
    {f g : (X.win w).Flags} {c} (hc : (X.win w).Cuts c f)
    (e : ∀ i, Equiv.Perm (Ω i))
    (hd : (X.win w).Cuts (fun i t => (M i).pull (e i) (w i) (c i t)) g) :
    P.gate e (V.showFlag (L.plain.copyFlag w f)) =
      V.showFlag (L.plain.copyFlag w g) := by
  apply (P.ops.gate e).toSound.cut_carries
    ((hc.map (L.plain.copyMap w)).map V.showMap)
    ((hd.map (L.plain.copyMap w)).map V.showMap)
  exact fun t => congrArg P.cuts.lim (funext fun i => ((V.view i).gate ..).symm)

namespace Lanes

variable {V} {B : Batch.{0,0} U} {m : Route G H B}
variable {T : P.Layouts (fun i => B.shares i)} (h : V.Lanes m T) (hw : L.Full m w)
include h hw

theorem show_assembleFlag [Panel.Session.API] [Panel.EvalAPI]
    {f : ((X.win w).power B).Flags}
    {z : ∀ i, B.shares i → BookPoint (Ω i)} (hz : P.Calm z)
    {c} (hc : ((X.win w).power B).Cuts c f)
    (hm : ∀ t, ∀ᶠ i in U.f, ∀ j, (M i).mark (z i j) t (w i) (c i t j).val) :
    V.showFlag ((L.patch m).assembleFlag w f) = P.eval T z := by
  have hT := h.clean_iff.mpr hw
  apply ((L.patch m).assembleFlag_cuts hw.full hc).map_eq V.showMap
    (CutSeq.Rep.cuts (P.spec.rep_eval hT hz))
  intro t
  rw [P.spec.cut_eval hT hz]
  apply V.showMap.map_lim_of_eq
  filter_upwards [h, hm t] with i hi him
  exact hi.show_assemble_slice (V.pos i) him

theorem turn_assembleFlag [Panel.Session.Moves]
    {f g : ((X.win w).power B).Flags}
    {c} (hc : ((X.win w).power B).Cuts c f)
    (e : ∀ i, B.shares i → Equiv.Perm (Ω i))
    (hd : ((X.win w).power B).Cuts
      (fun i t => (B.shares i).vec fun j => (M i).pull (e i j) (w i) (c i t j).val) g) :
    P.turn T e (V.showFlag ((L.patch m).assembleFlag w f)) =
      V.showFlag ((L.patch m).assembleFlag w g) := by
  have ht := P.ops.turn (h.clean_iff.mpr hw)
  apply (ht e).toSound.cut_carries
    (((L.patch m).assembleFlag_cuts hw.full hc).map V.showMap)
    (((L.patch m).assembleFlag_cuts hw.full hd).map V.showMap)
  intro t
  apply (ht e).toSound.lim_of_back_forth (ht e⁻¹).toSound
  filter_upwards [h] with i hi
  exact hi.turn_assemble (V.pos i) (e i) (fun _ => rfl)

variable [U.CI] [CutRepAPI]
variable {f g : B.Path → (X.win w).Flags}
variable {c : ∀ i, B.shares i → ℝ → (X.win w).L i}

theorem show_roll [Panel.Session.API] [Panel.EvalAPI]
    {z : ∀ i, B.shares i → BookPoint (Ω i)} (hz : P.Calm z)
    (hf : (X.win w).Internal f)
    (hc : ∀ j : B.Path, (X.win w).Cuts (fun i => c i (j i)) (f j))
    (hm : ∀ t, ∀ᶠ i in U.f, ∀ j, (M i).mark (z i j) t (w i) (c i j t)) :
    V.showFlag ((L.patch m).assembleFlag w ((X.win w).roll B f)) = P.eval T z :=
  h.show_assembleFlag hw hz ((X.win w).roll_cuts B hf c hc) hm

theorem turn_roll [Panel.Session.Moves]
    (hf : (X.win w).Internal f) (hg : (X.win w).Internal g)
    (hc : ∀ j : B.Path, (X.win w).Cuts (fun i => c i (j i)) (f j))
    (e : ∀ i, B.shares i → Equiv.Perm (Ω i))
    (hd : ∀ j : B.Path, (X.win w).Cuts
      (fun i t => (M i).pull (e i (j i)) (w i) (c i (j i) t)) (g j)) :
    P.turn T e (V.showFlag ((L.patch m).assembleFlag w ((X.win w).roll B f))) =
      V.showFlag ((L.patch m).assembleFlag w ((X.win w).roll B g)) :=
  h.turn_assembleFlag hw ((X.win w).roll_cuts B hf c hc) e
    ((X.win w).roll_cuts B hg _ hd)

end Lanes

end WeightMonodromy.Sight.Views

end OAI.NumberTheory.Langlands
