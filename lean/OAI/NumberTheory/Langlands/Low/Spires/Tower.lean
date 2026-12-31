module

public import OAI.NumberTheory.Langlands.Low.Brew
public import OAI.NumberTheory.Langlands.LocalRecipe.ZoomFun
public import OAI.NumberTheory.Langlands.LocalWindow

/-!
# Constructing a `Church`: zoom on a family of passive windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Spires

open CategoryTheory.Langlands

open scoped Ac
open Filter
open scoped Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  [LocalLimitsKit.{0,0}]
  {I : Type} (U : UFrame I) {B : I → Cloud} [∀ i, (B i).Central]
  {u : I → Units} (A : ∀ i, System (B i) (u i))

local notation "C" => fun i => System.C (A i)
local notation "G" => U.brew B
local notation "see" => U.pass B
variable {X Y : (U.brew B).N} {c d : ℝ}

abbrev raw : LocalRecipe U C :=
  { LocalRecipe.standard U C with
    depth := fun i => (u i).depth
    positive := fun i => (u i).positive
    depth_eq := fun i => (u i).depth_eq }

def point (i) : Eval (A i).C :=
  Classical.choice (Filter.nonempty_of_neBot (MeasureTheory.ae (evalLaw (A i).C)))

@[instance_reducible] def recipe : LocalRecipe U C :=
  (raw U A).atPoint (point A)

local notation "R" => recipe U A
local notation "P" => LocalRecipe.plan R

instance : Subsingleton (Eval (recipe U A).plan.cat) :=
  (raw U A).subsingleton_atPoint (point A)

omit [Serre.Available] [Brew] [LocalLimitsKit] in
theorem mean (i : I) (H : (A i).C) :
    (R).mean i H = len (A i).C H / (u i).depth 1 := by
  rw [recipe, LocalRecipe.atPoint_mean, LocalRecipe.scale_apply, evlen_eq_scalar]

@[instance_reducible] def family (i) : TFun (G).N (FB (A i).C) where
  toAF := (see i).seq (A i).F.toAF
  mul X Y := (A i).F.mul (see i X) (see i Y)
  mul_nat f g := (A i).F.mul_nat ((see i).map f) ((see i).map g)
  assoc X Y Z := (A i).F.assoc (see i X) (see i Y) (see i Z)
  braid X Y := (A i).F.braid (see i X) (see i Y)
  unit := (A i).F.unit
  lunit X := (A i).F.lunit (see i X)
  runit X := (A i).F.runit (see i X)

omit [LocalLimitsKit] in
theorem ok (X : (G).N) : (R).ZoomOK (fun i => family U A i X) := by
  refine ⟨(G).W.rank X + 1, ?_⟩
  filter_upwards [(U.tendsto_brew_rank B X).eventually_le_const (lt_add_one _)] with i hi
  apply Eventually.of_forall
  intro e
  rw [evlen_eq_scalar]
  exact le_of_eq_of_le ((A i).light.rank_eq (see i X)) hi

@[instance_reducible] def zoom : TFun (G).N (FB (R).cat) :=
  (R).zoomFromT (family U A) (ok U A)

local notation "F" => zoom U A
local notation "W" => eval F

abbrev stitch (s : RawCut U A d X) : Sb (W d X) :=
  (P).sub (W d X) s

theorem stitch_len (s : RawCut U A d X) :
    Tendsto (fun i => (len _).sb (s i) / (u i).depth 1) U.f (𝓝 ((len _).sb (stitch U A s))) :=
  ((R).transfers.sb (W d X) s).congr' (.of_forall fun i => mean U A i (s i).obj)

theorem tail (d : ℝ) (X Y : (G).N) (h : ∀ᶠ i in U.f, Nonempty (IsoA (see i X) (see i Y))) :
    Nonempty (IsoA (W d X) (W d Y)) := by
  have k : ∀ᶠ i in U.f, ∃ f : Mor ((W d X).rep i) ((W d Y).rep i), f.IsIso := by
    refine h.mono fun i ⟨e⟩ => ?_
    let e' := (eval (A i).F ((u i).depth d)).iso e
    exact ⟨e'.hom, e'.hom_isIso⟩
  obtain ⟨_, hf⟩ := U.eventually_exists.mp k
  exact ⟨((P).map_isIso (W d X) (W d Y) hf).iso⟩

local notation "S" => stitch U A

theorem onto : Function.Surjective (stitch U A (X := X) (d := d)) :=
  (P).sub_surjective _

theorem stitch_top (d X) : stitch U A (X := X) (d := d) (fun _ => ⊤) = ⊤ :=
  (P).sub_top _

theorem stitch_bot (d X) : stitch U A (X := X) (d := d) (fun _ => ⊥) = ⊥ :=
  (P).sub_bot _

theorem stitch_sup (s t : RawCut U A d X) :
    S (fun i => s i ⊔ t i) = S s ⊔ S t :=
  (P).sub_sup (W d X) s t

theorem stitch_inf (s t : RawCut U A d X) :
    S (fun i => s i ⊓ t i) = S s ⊓ S t :=
  (P).sub_inf (W d X) s t

theorem up_map (h : c ≤ d) :
    up (F X) h = (P).map (W c X) (W d X) (fun i => up _ ((u i).mono h)) :=
  (R).up_zoom _ (ok U A X) h

theorem stitch_push (f : Mor X Y) (s : RawCut U A d X) :
    S (fun i => ((eval (A i).F _).map ((see i).map f)).push (s i)) =
      ((W d).map f).push (S s) :=
  (P).sub_push (W d X) (W d Y) (fun i => (eval (A i).F _).map ((see i).map f)) s

theorem stitch_up_push (h : c ≤ d) (s : RawCut U A c X) :
    stitch U A (d := d) (fun i => (up _ ((u i).mono h)).push (s i)) =
      (up (F X) h).push (S s) := by
  rw [up_map]
  exact (P).sub_push (W c X) (W d X) (fun i => up _ ((u i).mono h)) s

theorem stitch_down_push (h : c ≤ d) (s : RawCut U A d X) :
    stitch U A (d := c) (fun i => (down _ ((u i).mono h)).push (s i)) =
      (down (F X) h).push (S s) :=
  (P).sub_push (W d X) (W c X) (fun i => down _ ((u i).mono h)) s

theorem stitch_pull (f : Mor X Y) (s : RawCut U A d Y) :
    S (fun i => ((eval (A i).F _).map ((see i).map f)).pull (s i)) =
      ((W d).map f).pull (S s) :=
  (P).sub_pull (W d X) (W d Y) (fun i => (eval (A i).F _).map ((see i).map f)) s

theorem stitch_up_pull (h : c ≤ d) (s : RawCut U A d X) :
    stitch U A (d := c) (fun i => (up _ ((u i).mono h)).pull (s i)) =
      (up (F X) h).pull (S s) := by
  rw [up_map]
  exact (P).sub_pull (W c X) (W d X) (fun i => up _ ((u i).mono h)) s

theorem stitch_down_pull (h : c ≤ d) (s : RawCut U A c X) :
    stitch U A (d := d) (fun i => (down _ ((u i).mono h)).pull (s i)) =
      (down (F X) h).pull (S s) :=
  (P).sub_pull (W d X) (W c X) (fun i => down _ ((u i).mono h)) s

end OAI.NumberTheory.Langlands.Low.Spires
