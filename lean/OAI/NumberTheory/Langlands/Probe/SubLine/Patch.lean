module

public import OAI.NumberTheory.Langlands.Probe.Region
public import OAI.NumberTheory.Langlands.Probe.Meshes

/-!
# Unmarked patches: restriction to arbitrary sets of levels
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG CategoryTheory.Functor

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

namespace SubLine

variable (d : ι → ℕ) (s : Set (ι → G))

/-- Patch shape. No totalization or other marking, just the line category. -/
abbrev shape : Shape := (lin (SubLine d s)).bar

/-- Diagrams on the patch. -/
abbrev cat (T : DGCat) := shape d s ⤇ T

/-- The shape map including patch into probe. -/
abbrev inclusion : (shape d s).Hom (Probe.shape G d) :=
  (spec G d).incl.comp ((tw.ι _).comp (lin.map (inc d s))).bar

/-- Restriction to the patch, forgetting all marks/cubes. -/
abbrev restrict (T : DGCat) : Strict (Probe.cat G d T) (cat d s T) :=
  (inclusion d s).pull T

variable {d s} {T : DGCat}

/-- At the level of ordinary functors. -/
abbrev lines (X : Diag (shape d s) T) : SubLine d s ⥤ T.Obj :=
  lin.ι _ ⋙ (show Enh _ _ from X).h

lemma lines_of_pull {s' : Set (ι → G)} (F : SubLine d s ⥤ SubLine d s') [F.Additive]
    (X : Diag (shape d s') T) :
    lines (((lin.map F).bar.pull T).obj X) = F ⋙ lines X := by
  change lin.ι _ ⋙ ((show Enh _ _ from X).comp (lin.map F).enh).h = _
  rw [DGCat.Obj.comp_h, Strict.enh_h, ← Functor.assoc, lin.ι_map, Functor.assoc]

variable (d s) in
lemma lines_restrict (X : Diag (Probe.shape G d) T) :
    lines ((restrict d s T).obj X) = inc d s ⋙ Probe.lines X := by
  rw [restrict, inclusion, Shape.Hom.comp_pull]
  change lin.ι _ ⋙ (((spec G d).under X).comp ((tw.ι _).comp (lin.map (inc d s))).enh).h = _
  rw [DGCat.Obj.comp_h, Strict.enh_h, Strict.comp_h, Functor.assoc, ← Functor.assoc,
    lin.ι_map, Functor.assoc, ← Functor.assoc (lin.ι _)]
  rfl

variable (d) {t u : Set (ι → G)}

/-- Inclusion of patches. -/
abbrev widen (h : s ⊆ t) : SubLine d s ⥤ SubLine d t := FullDom.widen (fun _ hx => h hx)

/-- Inclusion as shape map. -/
abbrev widenMap (h : s ⊆ t) : (shape d s).Hom (shape d t) :=
  (lin.map (widen d h)).bar

/-- Forget levels. -/
abbrev trim (h : s ⊆ t) (T : DGCat) : Strict (cat d t T) (cat d s T) :=
  (widenMap d h).pull T

lemma lines_trim (h : s ⊆ t) (X : Diag (shape d t) T) :
    lines ((trim d h T).obj X) = widen d h ⋙ lines X :=
  lines_of_pull _ _

lemma widenMap_trans (h : s ⊆ t) (k : t ⊆ u) :
    widenMap d (h.trans k) = (widenMap d k).comp (widenMap d h) := by
  rw [widenMap, widenMap, widenMap, ← Strict.comp_bar]
  rfl

lemma inclusion_widenMap (h : s ⊆ t) :
    (inclusion d t).comp (widenMap d h) = inclusion d s := by
  change (spec G d).incl.comp ((((tw.ι _).comp (lin.map (inc d t))).bar).comp
    (lin.map (widen d h)).bar) = _
  rw [← Strict.comp_bar]
  rfl

lemma trim_trans (h : s ⊆ t) (k : t ⊆ u) (T : DGCat) :
    trim d (h.trans k) T = (trim d h T).comp (trim d k T) := by
  rw [trim, widenMap_trans, Shape.Hom.comp_pull]

lemma trim_restrict (h : s ⊆ t) (T : DGCat) :
    (trim d h T).comp (restrict d t T) = restrict d s T := by
  rw [trim, restrict, ← Shape.Hom.comp_pull, inclusion_widenMap]


end SubLine

universe u

namespace SubLine

/-- A patch for detecting transformations of rational probes. -/
inductive Patch (s : Set (ι → ℚ)) : Prop where
  /-- Contains a tail. -/
  | tail (x) (sub : Set.Ici x ⊆ s)
  /-- Has bottom element, around which it contains a box. -/
  | base (x y) (lt : ∀ i, x i < y i) (sub : Set.Icc x y ⊆ s) (bot : s ⊆ Set.Ici x)

lemma Patch.of_Icc (x y : ι → ℚ) (lt : ∀ i, x i < y i) :
    Patch (Set.Icc x y) :=
  .base _ _ lt .rfl Set.Icc_subset_Ici_self

/-- Patch restriction and left Kan estimates (seam; P4, used in lift:restriction). -/
class PatchAPI : Prop where
  bijective {ι : Type} [Finite ι] {s : Set (ι → ℚ)}
    (patch : Patch s) {d : ι → ℕ} {T : DGCat.{u}} [Stable T]
    (X Y : (Probe.cat ℚ d T).Obj) :
    Function.Bijective ((restrict d s T).h.map (X := X) (Y := Y))
  lan {ι : Type} [Finite ι] {x y : ι → ℚ} {s t : Set (ι → ℚ)}
    (lt : ∀ i, x i < y i) (start : Set.Icc x y ⊆ s)
    (sub : s ⊆ t) (bot : t ⊆ Set.Ici x)
    {d : ι → ℕ} {T : DGCat.{u}} [Stable T]
    (X : (Probe.cat ℚ d T).Obj) (Y : (cat d t T).Obj) :
    Function.Bijective ((trim d sub T).h.map (X := (restrict d t T).obj X) (Y := Y))

/-- Integer boxes carry all diagrams freely (seam). One-sided Kan on larger patches. -/
class BoxAPI : Prop where
  equivalence {ι : Type} [Finite ι] (d : ι → ℕ) (x : ι → ℤ)
    (T : DGCat.{u}) [Stable T] :
    (restrict d (box d x) T).h.IsEquivalence
  lan {ι : Type} [Finite ι] {d : ι → ℕ} (x : ι → ℤ) {s t : Set (ι → ℤ)}
    (start : box d x ⊆ s) (sub : s ⊆ t) (bot : t ⊆ Set.Ici x)
    {T : DGCat.{u}} [Stable T]
    (X : (Probe.cat ℤ d T).Obj) (Y : (cat d t T).Obj) :
    Function.Bijective ((trim d sub T).h.map (X := (restrict d t T).obj X) (Y := Y))
  ran {ι : Type} [Finite ι] {d : ι → ℕ} (x : ι → ℤ) {s t : Set (ι → ℤ)}
    (start : box d x ⊆ s) (sub : s ⊆ t)
    (top : t ⊆ Set.Iic (fun i => x i + d i))
    {T : DGCat.{u}} [Stable T]
    (X : (cat d t T).Obj) (Y : (Probe.cat ℤ d T).Obj) :
    Function.Bijective ((trim d sub T).h.map (X := X) (Y := (restrict d t T).obj Y))

end SubLine
end OAI.NumberTheory.Langlands.Probe
