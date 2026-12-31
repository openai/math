module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Tie
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal

/-!
# Packing the interlaced pair

Horizontal `Tape` on a pair of slates.
Kernel of `bundle` pulled back equals the recipe kernel
(joint wave calibration).
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise
open Emission Stereo Supply PIT Cuisine Pair.Illum Hold Filter
open scoped Ac

open OrderDual in
theorem recover
    {D : Ac} [Abel D] [Measured D] {X Y : D}
    {Z : Type*} [GeneralizedBooleanAlgebra Z]
    {x : Z → Sb X} {y : Z → Sb Y} {μ : Z → ℝ}
    (l : Revenue x μ) (r : Revenue y μ)
    {f : Mor X Y} (e : f.Epic) (h : ∀ i, f.push (x i) ≤ y i) (i : Z) :
    f.pull (y i) = x i := by
  have k (z : Z) : len D (f.pull (y z)).quot = len D (y z).quot := by
    exact (len _).iso ((f.pull (y z)).proj_epic.iso (e.seq (y z).proj_epic)
      (by rw [Sb.ker_proj,Mor.ker_seq,Sb.ker_proj]))
  have t : Mask.Rich (fun z => toDual (f.pull (y z))) μ := by
    rw [Mask.rich_iff l.mass]
    simp_rw [rk_flip,k]
    exact fun _ _ => r.attain _ _
  exact congrFun (t.recovery
    (fun _ _ o => f.pull_mono (r.anti o))
    (fun z => (f.push_le_iff ..).mp (h z))
    ((revenue_iff l.mass).mp l).1) i

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}
  {u : (f.years I).Buttons} {s : ℕ → ℕ} {A B C : Face}

variable (x : Pearl f U m A) (y : Pearl f U m B) (g : A.Graft B C)
  (w : Interlaced C x y) (a : Tide.Primed U u s C m)

open Classical in
def bundle : Tape (f.press m) (x.slate.box.mul y.slate.box) (joint x y g w a).slate.box :=
  fun i => if c : CatWords (x.bag i) (y.bag i) ((joint x y g w a).bag i)
    then knotMat (f.press m) i c.add (((f.years I) i).wires.mul (x.aux i) (y.aux i))
    else 0

theorem bundle_year (i : I)
    (c : CatWords (x.bag i) (y.bag i) ((joint x y g w a).bag i)) :
    let M := f.press m
    let r := joint x y g w a
    let k := ((f.years I) i).wires
    let b := bundle x y g w a
    ∃ v : Mor (M.wire i ((x.slate.box i).mul (y.slate.box i)))
        (M.wire i (r.slate.box i)),
      v.IsIso ∧ b.map (f.lamp m) i = (f.lamp m i).eval.map v ∧
      Pane
        (zip ((M.R i).mul c.add) (k.mul (x.aux i) (y.aux i)).hom)
        (M.mult i (x.slate.box i) (y.slate.box i) ≫ₐ v)
        (stage M i (deg (x.bag i)) (k (x.aux i)))
        (stage M i (deg (y.bag i)) (k (y.aux i)))
        (stage M i (deg (r.bag i)) (k (r.aux i))) := by
  intro M r k b
  obtain ⟨v,iv,fv,d⟩ := tie M i c.add (k.mul (x.aux i) (y.aux i))
  refine ⟨v,iv,?_,d⟩
  unfold Tape.map Tape.val b bundle
  erw [dite_eq_left c]
  exact (congrArg (f.lamp m i).eye.map fv).trans ((f.lamp m i).eye.map_passive v)

variable [Serre.Available.{0}]

theorem bundle_iso :
    (mealMap U (f.lamp m) (bundle x y g w a)).IsIso := by
  apply mealMap_isIso_of_annual
  filter_upwards [splice_text x y g] with i c
  obtain ⟨v,h,e,-⟩ := bundle_year x y g w a i c
  rw [e]
  exact ((f.lamp m i).eval.iso h.iso).hom_isIso

theorem bundle_buy {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z}
    {wide fee} (good : r.Good (m.station U C) wide fee)
    (high : wide (x.fare+y.fare)) (z : Z) :
    (mealMap U (f.lamp m) (bundle x y g w a)).pull (r.k (x.fare+y.fare) _ z)
      = r.k (x.fare+y.fare) _ z := by
  let j := joint x y g w a
  exact recover (good.earns high w) (good.earns high j.wave)
    (bundle_iso x y g w a).epic
    (good.sends high w high j.wave le_rfl
      ((joint_year x y g w a).mono fun _ h => le_of_eq h.symm) _) z

end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
