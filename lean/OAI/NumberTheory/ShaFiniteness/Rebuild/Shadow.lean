module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Portal
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-!
# Shadow of packed views
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack.Portal
open StagePortal

variable {P : Pack D} {S : Square D} (T : P.Portal S)
variable {X Y : P.Cuts}

variable (s : S.menu)

abbrev stamp (i) := requestAt T.sub s i

def view (X : P.Cuts) : (S.slot s).obj.Cut :=
  (T.sLink s).cut fun i => (P.b i).view (T.stamp s i) (X i)

theorem view_lo : T.view s P.lo = ⊥ := by
  rw [view,← (T.sLink s).cut_bot]
  exact congrArg _ (funext fun i => (P.b i).view_lo (T.stamp s i))

theorem view_hi : T.view s P.hi = ⊤ := by
  rw [view,← (T.sLink s).cut_top]
  exact congrArg _ (funext fun i => (P.b i).view_hi (T.stamp s i))

theorem view_grade (hx : P.Good X) (hy : P.Good Y) {f : D.R} (hf : f.Good D.n) :
    T.view s (P.ker f X Y) = T.view s X ⊓ ((S.slot s).vert f).comap (T.view s Y) ∧
    T.view s (P.img f X Y) = ((S.slot s).vert f).map (T.view s X) ⊔ T.view s Y := by
  unfold view BAction.vert
  rw [← T.map_act,← Link.cut_comap,← Link.cut_map,← Link.cut_inf,← Link.cut_sup]
  have g i := (P.resp i).view_grade (T.stamp s i) (hx i) (hy i) hf.rat
  exact ⟨congrArg _ (funext fun i => (g i).1),congrArg _ (funext fun i => (g i).2)⟩


theorem branch_view (σ) (X) :
    (S.slot s).branch σ (T.view s X) = (T.sLink s).cut (fun i =>
      ((P.resp i).slot (T.stamp s i)).branch σ ((P.b i).view (T.stamp s i) (X i))) := by
  rw [BAction.branch,BAction.pr,view,← T.map_act,← Link.cut_map]
  rfl

theorem split_view (hx : P.Good X) : (S.slot s).Split (T.view s X) := by
  intro σ
  rw [T.branch_view]
  exact Link.cut_mono _ fun i => (P.resp i).split_view (T.stamp s i) (hx i) σ

theorem cal_branch (σ) (hx : P.Good X) :
    (S.slot s).Cal ((S.slot s).branch σ (T.view s X)) := by
  rw [T.branch_view]
  apply T.cal
  exact Eventually.of_forall fun i => (P.resp i).cal_branch (T.stamp s i) σ (hx i)

theorem len_branch (σ) (hx : P.Good X) :
    len ((S.slot s).branch σ (T.view s X)) = s.val.width / D.g * P.length X := by
  rw [T.branch_view]
  apply ((T.sLink s).reads_len _).unique
  exact (hx.rank.const_mul _).congr fun i => ((P.resp i).len_branch (T.stamp s i) σ (hx i)).symm

end Pack.Portal
end OAI.NumberTheory.ShaFiniteness
