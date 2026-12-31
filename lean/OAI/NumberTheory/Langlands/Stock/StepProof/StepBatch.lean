module

public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.BatchStorage
import OAI.NumberTheory.Langlands.Stock.StepSplit
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
The batch (over sequence wires). Extending to all passive arrows uses the
fact that moves and whiskers here already know how to handle fractions:
each operation on arrows respects composition. Hence it sends passive arrows
to expected passive arrows even after adjoining inverses.
-/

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

def mass (H : I → Ac.{0}) [∀ i, Abel (H i)] [∀ i, Tensor (H i)] [∀ i, Measured (H i)]
    [∀ i, TensorMeasured (H i)] (i : I) : SpoolData (H i) where
  mass X := len _ X
  nonneg := (len _).nonneg
  zero := (len _).zero
  add := (len _).bip
  one := len_tUnit _
  mul := len_tObj

@[instance_reducible]
def seq (X : (P).cat) : U.spool (mass H) := ⟨X.rep, (P).ok_rep X⟩

@[instance_reducible]
def batch : (Q).Batch (mass H) where
  F i := (W i).F
  ten i := (W i).port.ten
  transfers := U.ranked_transfers _
  len_cyl i _ Y p := by
    rw [(W i).port.sz, Sound.unit, (h i).len_eq, div_one]
    rfl
  ok X := (Q).ok_rep (G ((P).obj X.1 X.2))

local notation "B" => batch U W h

theorem frac : (B).Fractions := by
  intro X Y f
  obtain ⟨g, rfl⟩ := raw_onto U W _ _ f
  refine ⟨fun _ => aid _, g, ?_, ?_⟩
  · exact .aid _
  · exact Mor.aid_seq _

def desk : (B).echo.Controller (U.store S) :=
  (B).controller (fun i => (W i).ctrl) (frac U W h)

local notation "A" => TensorPP.active (ULPlan.Batch.echo B)
local notation "j" => seq U
local notation "D" => desk U W h

variable {X Y Z : (U.ranked H).cat}


/-- Reference arrow as seen from the batch. -/
def old (f : Mor X Y) : Mor ((B).eval (j X)) ((B).eval (j Y)) := (G).map f

theorem old_map (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    old U W h ((P).map X Y f) =
      (B).eval.map (U.spoolMor (mass H) (j X) (j Y) f) :=
  Step.functor_map U W h X Y f

private theorem old_seq (f : Mor X Y) (g : Mor Y Z) :
    old U W h (f ≫ₐ g) = old U W h f ≫ₐ old U W h g :=
  (G).map_seq f g

private theorem adapt (l : AF (P).cat (P).cat)
    (μ : ∀ X Y : (P).cat, Mor ((B).eval (j X)) ((B).eval (j Y)) →
      Mor ((B).eval (j (l X))) ((B).eval (j (l Y))))
    (comp : ∀ X Y Z a b, μ X Z (a ≫ₐ b) = μ X Y a ≫ₐ μ Y Z b)
    (ok : ∀ X Y f, μ X Y (old U W h ((P).map X Y f)) =
      old U W h (l.map ((P).map X Y f)))
    (f : Mor X Y) :
    μ X Y (old U W h f) = old U W h (l.map f) := by
  obtain ⟨Z, s, g, hs, e⟩ := (P).roof f
  have k : (old U W h (l.map ((P).map Z X s))).Epic :=
    ((G).map_isIso (l.map_isIso hs)).epic
  apply k.cancel.mp
  rw [← old_seq, ← l.map_seq, e, ← ok, ← ok, ← comp, ← old_seq, e]

theorem move_old (m) (f : Mor X Y) :
    (D).stored.move m (old U W h f) = old U W h f := by
  refine adapt U W h (.id _) (fun _ _ => (D).stored.move m)
    (fun _ _ _ => (D).stored.move_seq m) ?_ f
  intro X Y f
  change _ = old U W h ((P).map _ _ _)
  rw [old_map, Stored.move_passive]

theorem wr_old (f : Mor X Y) (Z) :
    (A).wr (old U W h f) (j Z) = old U W h (f ▷ₐ Z) := by
  refine adapt U W h (tRight Z) (fun _ _ f => (A).wr f (j Z))
    (fun _ _ _ _ _ => (A).wr_seq ..) ?_ f
  intro X Y f
  change _ = old U W h ((P).map X Y f ▷ₐ Z)
  rw [← (P).map_whiskerRight, old_map, Active.wr_passive, old_map]
  rfl

theorem wl_old (Z) (f : Mor X Y) :
    (A).wl (j Z) (old U W h f) = old U W h (Z ◁ₐ f) := by
  refine adapt U W h (tLeft Z) (fun _ _ => (A).wl (j Z))
    (fun _ _ _ _ _ => (A).wl_seq ..) ?_ f
  intro X Y f
  change _ = old U W h (Z ◁ₐ (P).map X Y f)
  rw [← (P).map_whiskerLeft, old_map, Active.wl_passive, old_map]
  rfl

end OAI.NumberTheory.Langlands.Stock.StepProof
