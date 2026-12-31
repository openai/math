module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Grow
public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.UFrame.UltraDiag
public import OAI.NumberTheory.Langlands.UFrame.Moves
public import OAI.NumberTheory.Langlands.TFunAcross
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Enlarging by a step

Even before increasing the speed, an annual coefficient stock can be enlarged
by taking a rank step, using the diagonal on both passive and active
categories. The Mount is explicit: predicate map, functor on active arrows
and position map use constant families.

Here we derive the Extension, including the dictionary back to step storage.
This gives one enlargement in the setup of MS `presentations`:34–44.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
open Expand
open scoped Ac

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {M : Ac} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
  {S : Store} {W : Stock M S} {h : W.F.Scales 1}
  (R : Stock.Step U (fun _ => W) (fun _ => h))

local notation "Δ" => U.rankedDiagT M
local notation "dA" => U.rankedDiag W.C
local notation "Q" => U.ranked (fun _ => W.C)

abbrev stock := R.stock.pull Δ

/-- Trivial on objects, agrees on arrows via constant families. -/
def iso : AI (W.F.seq dA) (stock R).F where
  app X := .refl _
  natural {X Y} f := by
    rw [IsoA.refl_hom, IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid]
    exact (R.map (Δ X) (Δ Y) (fun _ => f)).symm

abbrev pp : W.F.pp.Hom (stock R).F.pp := (iso R).across (U.rankedDiag_scales W.C).exact

theorem pp_eq {X} (a : Sb (W.F X)) :
    pp R a = (Q).sub ((stock R).F X) (fun _ => a) := by
  change (aid _).push ((dA).sub a) = _
  rw [Mor.aid_push]
  exact U.rankedDiag_sub _ _

theorem move_pp (m) {X} (a : Sb (W.F X)) :
    pp R ((W.ctrl.run m).wireSb a) =
      ((stock R).ctrl.run ((U.diagStore S).move m)).wireSb (pp R a) := by
  rw [pp_eq, pp_eq]
  exact (R.move_sub (fun _ => m) (Δ X) (fun _ => a)).symm

variable [W.Sound]

def emb : W.port.Emb (stock R).port where
  toHom := pp R
  app_cyl Y X a := by
    change pp R (W.port.cyl Y a) = (R.stock.port.pull Δ).cyl Y (pp R a)
    rw [pp_eq, pp_eq, Porthole.pull_cyl, U.rankedDiagT_mul, IsoA.refl_hom,
      R.stock.F.map_aid, Mor.aid_push]
    exact (R.cyl_sub (Δ X) (Δ Y) (fun _ => a)).symm
  rk_app a := by
    change (len _).sb (pp R a) / R.stock.port.W = (len _).sb a / W.port.W
    rw [Stock.Sound.unit, Stock.Sound.unit, AI.len_across]
    exact congrArg (· / (1 : ℝ)) ((U.rankedDiag_scales W.C).len_eq _)

/-- Mount by the diagonal. The support argument uses that the image
of the top region is the top region in step storage. -/
@[implicit_reducible]
def mount : Mount W (stock R) (U.diagStore S) where
  e := emb R
  moves := move_pp R
  supports {X} _ _ h := (U.diagStore S).supports (D := (stock R).ctrl.storage X)
    h (fun a => pp R a) (fun m => move_pp R m _) (Storage.supports_top ..)
  push := dA
  scales := U.rankedDiag_scales W.C
  iso := iso R
  cuts _ := rfl

theorem sound_stock : (stock R).Sound := by
  refine R.stock.sound_pull _ (fun r hr => ?_)
  obtain ⟨X, h⟩ := Stock.Sound.avail (W := W) r hr
  exact ⟨X, ((mount R).e.asSpec.rank_eq X).symm.trans h⟩

theorem read {X Y} (f : Mor ((mount R).composite X) ((mount R).composite Y)) :
    (mount R).read f = f := by
  change aid _ ≫ₐ f ≫ₐ aid _ = _
  rw [Mor.aid_seq, Mor.seq_aid]

/-- Enlarge by a step; push is exactly the diagonal. -/
@[implicit_reducible]
def enlarge : Extension W :=
  (mount R).grow ((mount R).plus ⊥)

theorem marked (r s) : (enlarge R).Marked r s :=
  (mount R).plus_marked ⊥ r s disjoint_bot_left

theorem sound : (enlarge R).V.Sound :=
  letI := sound_stock R
  (mount R).grow_sound ((mount R).plus ⊥)

theorem seed (r : S.Region) : (enlarge R).seed r = U.cls (fun _ => r) :=
  sup_bot_eq _

theorem bank {r : S.Region} (hr : S.Bank r) :
    (enlarge R).T.Bank ((enlarge R).seed r) := by
  rw [seed]
  exact (U.store_bank ..).mpr (.of_forall fun _ => hr)

theorem move (m) {X Y} (f : (enlarge R).V.arr X Y) :
    (enlarge R).V.stored.move m f = R.stock.stored.move m (X := Δ X) (Y := Δ Y) f := by
  have h := (mount R).adjusted_move m f
  rw [read, read] at h
  exact h.trans (R.stock.pull_move Δ _ _)

theorem supports_iff (t) {X Y} (f : (enlarge R).V.arr X Y) :
    (enlarge R).V.stored.Supports t f ↔ R.stock.stored.Supports t (X := Δ X) (Y := Δ Y) f := by
  unfold Stored.Supports
  simp only [move]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Diagonal
