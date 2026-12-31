module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde.SondeSupport
import OAI.NumberTheory.Langlands.SessionTurn
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Fare

/-!
# Incidence gives frame recovery

The nets exhibit favorable arithmetic pairs, with near refinement
of the layout pieces. The resulting frame recovery in turn gives
the high frame sum as a split flag, allowing independent swings.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde

open Geometry.Langlands
open Sight ArithmeticGeometry.Langlands.Adic EN _root_.Filter Blocks
open scoped _root_.Topology

variable [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ} {i : Fin B.r}
variable (S : Sonde B t J i) {u : ℕ → PosReal}

attribute [local instance] CutRepAPI.complete

public abbrev wind (l : S.C.L) := S.P.turn (S.main l) (S.swing l)

variable [Panel.Session.Moves]

public lemma rigid (l) : (S.wind l).Rigid := S.P.ops.turn (S.clean_main l) _

variable [Panel.Session.API]

private lemma incident (j : B.X) {δ : ℕ → Type} [∀ n, Finite (δ n)]
    {L : S.P.Layouts δ} (hL : S.P.Clean L)
    {z : ∀ n, δ n → S.point n} (hz : S.P.Calm z)
    {R : ∀ n, S.lo j.1 n → δ n → Prop}
    (N : ∀ n, Net (S.O j.1 n) (L n) (S.ε n) (R n))
    (h : ∀ n b a, R n b a → ∀ c,
      let K := (S.P.P n).book c
      len _ c * (-(t.s n).fare p (S.ε n)) ≤ pairing (K (S.negO j n b)) (K (z n a))) :
    S.P.SplitScore L (S.low j) ∧ 0 ≤ pairing (S.low j) (S.P.eval L z) := by
  let E : S.P.Layouts (fun n => (N n).E) := fun n => (N n).layout
  have he : S.P.Clean E := .of_rate S.small (.of_forall fun n => (N n).defect)
  have h1 : S.P.Refines E (S.O j.1) (fun n => (N n).left) :=
    .of_rate S.small (.of_forall fun n => (N n).ref_left)
  have h2 : S.P.Refines E L (fun n => (N n).right) :=
    .of_rate S.small (.of_forall fun n => (N n).ref_right)
  have ho := S.here.calm_O j
  rw [low, ← S.P.spec.refines he (S.clean_O _) h1 ho,
    ← S.P.spec.refines he hL h2 hz]
  constructor
  · apply S.P.ops.split_refines he hL h2
    exact S.P.ops.split_eval he (ho.comp _)
  · apply S.P.eval_pair_nonneg he (ho.comp _) (hz.comp _) (t.tendsto_fare_zero p S.small)
    refine .of_forall fun n a c => ?_
    rw [← mul_neg]
    exact h n _ _ ((N n).edge a) c

section
variable [Panel.BookAPI]

private lemma cross (j k : B.X) : 0 ≤ pairing (S.low j) (S.here.high k) := by
  refine (S.incident j (S.here.clean_H k.1) (S.here.calm_H k)
    (fun n => (S.file n).helper_net j.1 k.1) ?_).2
  intro n b a h c
  exact Skins.fitsHelper.pair h ((len _).nonneg c) ((S.here.scene n).sparse c)
    (by rw [Panel.book_rate, S.here.rate]) _ _

private lemma edge (l) (j : B.X) :
    S.P.SplitScore (S.main l) (S.low j) ∧ 0 ≤ pairing (S.low j) (S.wind l S.here.V) := by
  rw [wind, Act.V, S.P.turn_book (S.clean_main l) S.here.mild_V]
  refine S.incident j (S.clean_main l) (S.here.mild_V.calm.comap _)
    (fun n => (S.file n).main_net j.1 (l n)) ?_
  intro n b a h c
  dsimp only
  rw [posV, ← Reading.point_comap]
  exact Skins.fitsMain.pair h ((len _).nonneg c) ((S.here.scene n).sparse c)
    (by rw [Panel.book_rate, S.here.rate]) _

variable [CutRepAPI]

public lemma front (l) : 0 ≤ pairing (frameSum S.low) (S.wind l S.here.V) :=
  frameSum_nonneg (fun j => (S.edge l j).2)

public lemma recovery [Panel.Session.FrameAPI]
    {y} (hy : coneAdd S.here.F y = S.here.base)
    (he : pairing y y ≤ B.r * B.s * (1 - t.xBits.val)) :
    FrameRecovery (frameSum S.low) (frameSum S.here.high)
      S.here.F S.here.N (B.r * B.s * t.xBits.val) (B.r * B.s * (1 - t.xBits.val)) where
  opp := S.here.opp
  budget := by rw [S.here.full_energy]; ring
  low := S.low_bound
  high := S.here.high_bound hy he
  cross := frameSum_cross (S.cross)

end

private def fixX (n) : Subgroup (Equiv.Perm (S.Page n)) where
  carrier := {g | ∀ w, getX (g w) = getX w}
  one_mem' _ := rfl
  mul_mem' ha hb w := (ha _).trans (hb w)
  inv_mem' {g} h w := by simpa using (h (g⁻¹ w)).symm

omit [Panel.Session.API] in
private lemma high_fix (g : ∀ n, Equiv.Perm (S.Page n)) (h : ∀ n, g n ∈ S.fixX n)
    (j) : S.P.gate g (S.here.high j) = S.here.high j := by
  rw [Act.high, S.P.gate_eval (S.here.clean_H _) (S.here.calm_H j)]
  apply congrArg
  funext n a
  rw [posH, ← Reading.point_comap]
  apply congrArg
  let r := S.highLabel j.1 n a
  let c := r.cord (S.C.skins n) j.2 J
  have hx (w) : c.digit (g n w) = c.digit w :=
    congrArg (r.value (S.C.skins n) j.2) (h n w)
  ext w v
  change c.digit (g n w) = c.digit (g n v) ↔ c.digit w = c.digit v
  rw [hx,hx]

public lemma shelter [Panel.BookAPI] [CutRepAPI]
    (h : coneAdd (frameSum S.low) S.here.F = frameSum S.here.high) (l) :
    S.wind l (frameSum S.here.high) = frameSum S.here.high := by
  have hm := S.clean_main l
  apply S.P.ops.independent hm S.fixX
  · rw [← h]
    have h1 : S.P.SplitScore (S.main l) (frameSum S.low) :=
      frameSum_mem (S.P.ops.splitCone hm) (S.P.ops.splitClosed hm) (fun j => (S.edge l j).1)
    exact h1.add (S.P.split_book hm S.here.mild_F) hm
  · exact fun g hg => frameSum_fixed (S.P.ops.gate g).contraction (S.high_fix g hg)
  · exact .of_forall fun _ _ _ => getX_shear ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde
