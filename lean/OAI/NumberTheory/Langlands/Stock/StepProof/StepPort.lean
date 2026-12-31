module

public import OAI.NumberTheory.Langlands.Stock.StepProof.StepBatch
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! The port at stepped passive wires, with whiskers inherited from the batch. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Stock.StepProof

open scoped Ac

variable {I : Type} (U : UFrame I) {H : I → Ac.{0}} [∀ i, Abel (H i)]
  [∀ i, Tensor (H i)] [∀ i, Measured (H i)] [∀ i, TensorMeasured (H i)]
  {S : I → Store.{0}} (W : ∀ i, Stock (H i) (S i)) [∀ i, (W i).Sound]
  [Serre.Available.{0}] (h : ∀ i, (W i).F.Scales 1)

local notation "P" => U.ranked H
local notation "Q" => U.ranked fun i => C (W i)
local notation "G" => Step.functor U W h

local notation "B" => batch U W h
local notation "A" => TensorPP.active (ULPlan.Batch.echo B)
local notation "j" => seq U
local notation "D" => desk U W h

variable {X Y Z : (U.ranked H).cat}

section
variable {C E : Ac.{0}} [Abel E]

omit [Serre.Available]

private theorem graph_pull (F : AF C E) {X Y : C} (f : Mor (F X) (F Y)) :
    F.graphSb f = (F.map bip.fst ≫ₐ f - F.map bip.snd).pull ⊥ := by
  ext; simp [sub_eq_zero]

theorem agree {F L : AF C E} (d : F.pp.Hom L.pp)
    (μ : ∀ {X Y : C}, Mor (F X) (F Y) → Mor (L X) (L Y))
    (comp : ∀ {X Y Z : C} (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)),
      μ (f ≫ₐ g) = μ f ≫ₐ μ g)
    (sub : ∀ {X Y : C} (f g : Mor (F X) (F Y)), μ (f - g) = μ f - μ g)
    (pas : ∀ {X Y : C} (f : Mor X Y), μ (F.map f) = L.map f)
    (pull : ∀ {X Y : C} (f : Mor (F X) (F Y)) p,
      d.wireSb (f.pull p) = (μ f).pull (d.wireSb p))
    {X Y : C} (f : Mor (F X) (F Y)) : d.mapWire f = μ f := by
  apply L.graphSb_le_graphSb.mp
  apply le_of_eq
  rw [← d.wireSb_graph, graph_pull, pull, sub, comp, pas, pas, d.wireSb_bot, graph_pull]

end

def ten : TensorPP (G).pp.toRawPP where
  cyl Y {X} := (B).echo.cylSb (j Y) (X := j X)
  cyl_top Y {X} := (B).echo.cyl_top (j Y) (X := j X)
  cyl_bot Y {X} := (B).echo.cyl_bot (j Y) (X := j X)
  cyl_sup Y {X} := (B).echo.cyl_sup (j Y) (X := j X)
  cyl_inf Y {X} := (B).echo.cyl_inf (j Y) (X := j X)
  cyl_map Y _ _ f p := by
    have e := (B).echo.cyl_push (old U W h f) (j Y) p
    rw [wr_old] at e
    exact e
  cyl_pre Y _ _ f p := by
    have e := (B).echo.cyl_pull (old U W h f) (j Y) p
    rw [wr_old] at e
    exact e
  cyl_nat {X Y Z} f p := by
    have s : (D).stored.Supports ⊥ (old U W h f) :=
      fun _ _ _ => by rw [move_old, move_old]
    have hs : (D).Supports ⊤ (X := j X) p := ((D).storage _).supports_top p
    have e := (D).apart hs s disjoint_bot_right
    rw [wl_old] at e
    exact e
  cyl_assoc {X} p Y Z := by
    change (old U W h (tAssoc X Y Z).hom).push _ = _
    rw [← (P).map_tAssoc_hom, old_map]
    exact (B).echo.cyl_assoc (X := j X) p (j Y) (j Z)
  cyl_unit {X} p := by
    change (old U W h (tRUnit X).hom).push _ = _
    rw [← (P).map_tRUnit_hom, old_map]
    exact (B).echo.cyl_unit (X := j X) p

local notation "T" => ten U W h

theorem wr (f : Mor (G X) (G Y)) (Z) :
    (T).active.wr f Z = (A).wr (X := j X) (X' := j Y) f (j Z) :=
  agree ((T).cylWireHom Z)
    (fun {X Y} => fun f => (A).wr (X := j X) (X' := j Y) f (j Z))
    (fun {X Y V} f g => (A).wr_seq (X := j X) (X' := j Y) (X'' := j V) f g (j Z))
    (fun {X Y} => map_sub ((A).wrHom (j X) (j Y) (j Z)))
    (fun f => wr_old U W h f Z)
    (fun {X Y} f p => (B).echo.cyl_pull (X := j X) (X' := j Y) f (j Z) p)
    f

theorem wl (Z) (f : Mor (G X) (G Y)) :
    (T).active.wl Z f = (A).wl (j Z) (Y := j X) (Y' := j Y) f := by
  rw [Active.wl, wr]
  change old U W h (tBraid Z X).hom ≫ₐ _ ≫ₐ old U W h (tBraid Z Y).inv = _
  rw [← (P).map_tBraid_hom, ← (P).map_tBraid_inv, old_map, old_map]
  rfl

end OAI.NumberTheory.Langlands.Stock.StepProof
