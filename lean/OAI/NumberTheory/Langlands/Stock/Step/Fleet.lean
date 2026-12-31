module

public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.ULPlan.TensorFun
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Systems carried on a stock step

Each member of a fleet (a family of stocks) is visited by a tensor functor.
Collecting those functors makes a functor into the ranked category; seen
from that functor the stepped stock realizes the ultralimit of the seen
active systems. Support data is compatible with this ultralimit,
including resolution through a bank. This is used in building a twice
spooled horizon for paper 5.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Stock.Step

open WireSys Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {H : I → Ac.{0}}
  [∀ i, Abel (H i)] [∀ i, Measured (H i)] [∀ i, Tensor (H i)] [∀ i, TensorMeasured (H i)]
  {S : I → Store.{0}} {W : ∀ i, Stock (H i) (S i)}
  [Serre.Available.{0}] {h : ∀ i, (W i).F.Scales 1} (R : Step U W h)

local notation "P" => U.ranked H
local notation "Q" => U.ranked (fun i => C (W i))
local notation "G" => Step.functor U W h
local notation "ctr" => R.stock.ctrl

variable (X Y : (U.ranked H).cat)

theorem holds_sub (r : ∀ i, (S i).Region) (p : ∀ i, Sb ((W i).F (X.rep i)))
    (hs : ∀ᶠ i in U.f, (W i).ctrl.Supports (r i) (p i)) :
    (ctr).Supports (U.cls r) ((Q).sub (G X) p) := by
  intro a b hab
  obtain ⟨a,rfl⟩ := U.cls_surjective a
  obtain ⟨b,rfl⟩ := U.cls_surjective b
  change (R.ctrl.run _).wireSb _ = (R.ctrl.run _).wireSb _
  rw [R.move_sub, R.move_sub]
  exact (Q).sub_congr_ae _ ((hs.and ((U.store_agree S ..).mp hab)).mono fun _ e => e.1 e.2)

/-- Cut analogue of `lift`. -/
theorem resolve_sub (r : ∀ i, (S i).Region) (hr : (U.store S).Bank (U.cls r))
    (p : Sb (G X)) (hp : (ctr).Supports (U.cls r) p) :
    ∃ a, (Q).sub (G X) a = p ∧ ∀ i, (W i).ctrl.Supports (r i) (a i) := by
  classical
  obtain ⟨t,ht,htr,hpt⟩ := hp.shrink
  obtain ⟨m,hm,hm',-⟩ := hr.fresh ht
  rw [sup_eq_right.mpr htr] at hm'
  obtain ⟨m,rfl⟩ := U.cls_surjective m
  have he : ∀ᶠ i in U.f, (S i).act (m i) ⊤ ≤ r i := by
    ultra at hm'
    exact hm'
  obtain ⟨a,rfl⟩ := (Q).sub_surjective (G X) p
  refine ⟨fun i => if (S i).act (m i) ⊤ ≤ r i then ((W i).ctrl.run (m i)).wireSb (a i) else ⊥,
    Eq.trans ?_ (hpt.fix hm), fun i => ?_⟩
  · change _ = (R.ctrl.run _).wireSb _
    rw [R.move_sub]
    exact (Q).sub_congr_ae _ (he.mono fun _ e => ite_eq_left e)
  · dsimp only
    split
    · rename_i h
      exact (((W i).ctrl.storage _).supports_move (m i) (a i)).mono h
    · intro m n _
      change ((W i).ctrl.run _).wireSb _ = ((W i).ctrl.run _).wireSb _
      rw [RawPP.Hom.wireSb_bot, RawPP.Hom.wireSb_bot]

variable {N : Ac.{0}} [Tensor N] (k : ∀ i, TFun N (H i))
  (hk : ∀ X, (U.ranked H).ok (fun i => k i X))

local notation "T" => ULPlan.intoT (U.ranked H) k hk

theorem patchwork (X Y : N) (p : ∀ i, ((W i).sys.pull (k i)).pred X) :
    (Q).sub (G (T (X ⊗ₒ Y))) (fun i => ((W i).sys.pull (k i)).ten.cyl Y (p i)) =
      (R.stock.sys.pull T).ten.cyl Y ((Q).sub (G (T X)) p) := by
  rw [pull_cyl]
  change _ =
    ((G).map ((P).map (T X ⊗ₒ T Y) (T (X ⊗ₒ Y)) (fun i => ((k i).mul X Y).hom))).push (R.port.cyl _ _)
  rw [functor_map, R.cyl_sub, ← (Q).sub_push]
  exact (Q).sub_congr _ fun i => pull_cyl ..

/-- Graph formula, also on wires seen after precomposition with another functor. -/
theorem flotilla {M : Ac.{0}} (F : AF M N) (X Y)
    (f : ∀ i, (W i).arr (k i (F X)) (k i (F Y))) :
    (Q).sub (G (T (F (bip X Y)))) (fun i =>
      ((F.seq (k i).toAF).seq (W i).F).graphSb (X := X) (Y := Y) (f i)) =
      ((F.seq (T).toAF).seq R.stock.F).graphSb (X := X) (Y := Y)
        ((Q).map (G (T (F X))) (G (T (F Y))) f) := by
  have hm {X Y} (g : Mor X Y) : ((F.seq (T).toAF).seq R.stock.F).map g =
      (Q).map _ _ (fun i => ((F.seq (k i).toAF).seq (W i).F).map g) :=
    R.map (T (F X)) (T (F Y)) _
  simp only [AF.graphSb_as_ker, hm]
  rw [(Q).sub_ker _ (G (T (F Y))), (Q).map_sub, (Q).map_seq _ (G (T (F X)))]
  rfl

variable [∀ i, (W i).Sound]

def fleet :
    UL U (fun i => (W i).sys.pull (k i)) (R.stock.sys.pull T) where
  cls {X} := (Q).sub (G (T X))
  surj := (Q).sub_surjective _
  tendsto_len {X} p := by
    change Tendsto (fun i => (_ : ℝ) / (W i).port.W) U.f (𝓝 (_ / R.stock.port.W))
    simp only [Sound.unit, div_one]
    exact (U.ranked_transfers _).sb (G (T X)) p
  cls_top := (Q).sub_top _
  cls_bot := (Q).sub_bot _
  cls_sup {X} := (Q).sub_sup (G (T X))
  cls_inf {X} := (Q).sub_inf (G (T X))
  cls_map {X Y} f p := by
    change _ = ((G).map ((P).map (T X) (T Y) (fun i => (k i).map f))).push _
    rw [functor_map, ← (Q).sub_push]
    rfl
  cls_pre {X Y} f p := by
    change _ = ((G).map ((P).map (T X) (T Y) (fun i => (k i).map f))).pull _
    rw [functor_map, ← (Q).sub_pull]
    rfl
  cls_cyl Y _ p := R.patchwork k hk _ Y p

end OAI.NumberTheory.Langlands.Stock.Step
