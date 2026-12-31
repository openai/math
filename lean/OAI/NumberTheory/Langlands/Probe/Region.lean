module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.DG.FullDom

/-!
# Upper regions of probes
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable {ι G : Type}

/-- Full subcategory on exponents in a set. -/
abbrev SubLine (d : ι → ℕ) (s : Set (ι → G)) :=
  FullDom (fun l : Line G d => l.level ∈ s)

namespace SubLine

variable {d : ι → ℕ} {s : Set (ι → G)}

/-- Underlying exponent. -/
abbrev level (l : SubLine d s) : ι → G := l.val.level

/-- The subline at `x`. -/
abbrev mk (d : ι → ℕ) (x : ι → G) (hx : x ∈ s) : SubLine d s := ⟨bundle d x, hx⟩

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Inclusion. -/
abbrev inc (d : ι → ℕ) (s : Set (ι → G)) : SubLine d s ⥤ Line G d := FullDom.inc _

/-- Basis element. -/
abbrev edge (x y : SubLine d s) (m : Monom d x.level y.level) : x ⟶ y := m.edge

lemma edge_comp (x y z : SubLine d s) (m : Monom d x.level y.level) (n : Monom d y.level z.level) :
    edge x z (m.comp n) = edge x y m ≫ edge y z n := m.edge_comp n

universe v u

variable {d : ι → ℕ} {s : Set (ι → G)} {x y : SubLine d s}
  {M : Type*} [AddCommMonoid M] [Module ℚ M]

/-- Basis prescription. -/
def desc (x y : SubLine d s) (f : Monom d x.level y.level → M) : (x ⟶ y) →ₗ[ℚ] M :=
  QFree.desc (x := x.val) (y := y.val) f


lemma desc_edge (f : Monom d x.level y.level → M) (m) : desc x y f (edge x y m) = f m :=
  QFree.desc_gen (x := x.val) (y := y.val) f m

lemma by_edge (a b : (x ⟶ y) →ₗ[ℚ] M)
    (h : ∀ m, a (edge x y m) = b (edge x y m)) (f) : a f = b f :=
  QFree.by_gen (x := x.val) (y := y.val) a b h f

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℚ D]
  (obj : SubLine d s → D)
  (map : ∀ x y : SubLine d s, Monom d x.level y.level → (obj x ⟶ obj y))
  (map_id : ∀ x, map x x (Monom.id d x.level) = 𝟙 _)
  (map_comp : ∀ x y z m n, map x z (Monom.comp m n) = map x y m ≫ map y z n)
include map_id map_comp

/-- Extend monomial data linearly. -/
def lift : SubLine d s ⥤ D where
  obj := obj
  map {_ _} := desc _ _ (map _ _)
  map_id x := (desc_edge (map x x) _).trans (map_id x)
  map_comp {x y z} f g := by
    let a := fun x y => desc x y (map x y)
    refine by_edge ((a x z).comp (Linear.rightComp ℚ _ g))
      ((Linear.rightComp ℚ _ (a y z g)).comp (a x y)) (fun m => ?_) f
    refine by_edge ((a x z).comp (Linear.leftComp ℚ _ (edge x y m)))
      ((Linear.leftComp ℚ _ (a x y (edge x y m))).comp (a y z)) (fun n => ?_) g

    change desc _ _ _ (edge x y m ≫ edge y z n) =
      desc _ _ _ (edge x y m) ≫ desc _ _ _ (edge y z n)
    rw [← edge_comp, desc_edge, desc_edge, desc_edge, map_comp x y z]

instance : (lift obj map map_id map_comp).Additive where
  map_add := (desc _ _ (map _ _)).map_add _ _

instance : (lift obj map map_id map_comp).Linear ℚ where
  map_smul _ _ := (desc _ _ (map _ _)).map_smul _ _

lemma lift_obj (x) : (lift obj map map_id map_comp).obj x = obj x := rfl

lemma lift_edge (m) : (lift obj map map_id map_comp).map (edge x y m) = map x y m :=
  desc_edge (map x y) m

end SubLine

/-- Nonempty upper set of exponents. -/
structure Region (ι G : Type) [LinearOrder G] where
  set : Set (ι → G)
  nonempty : set.Nonempty
  upper : IsUpperSet set

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

lemma Koszul.le_level (d : ι → ℕ) (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h) (s) :
    x ≤ level d x i h s := by
  intro j
  rw [level, Pi.add_apply, le_add_iff_nonneg_right]
  obtain rfl | ne := eq_or_ne j i
  · rw [axis_here]
    exact Finset.sum_nonneg fun k _ => by unfold weight; split <;> simp [hh]
  · rw [axis_away ne]

namespace Region

open CategoryTheory.Limits

variable (R : Region ι G) (d : ι → ℕ)

/-- Region cube. -/
abbrev cube (x : ι → G) (hx : x ∈ R.set) (i : ι) {h : G} (hh : 0 ≤ h) :
    (Fin (d i + 1) → Bool) ⥤ SubLine d R.set :=
  FullDom.lift (koszul d x i hh) fun s => R.upper (Koszul.le_level d x i hh s) hx

/-- Region Koszul total complex. -/
abbrev ks (x : ι → G) (hx : x ∈ R.set) (i : ι) {h : G} (hh : 0 ≤ h) :=
  Cube.tot (R.cube d x hx i hh)

/-- Region specification. -/
def spec : KillSpec (cpx (SubLine d R.set)) where
  rel X := ∃ x hx i h, ∃ (hh : 0 ≤ h), X = R.ks d x hx i hh

/-- Region shape. -/
abbrev shape := (R.spec d).shape

/-- Corner vertex in region. -/
abbrev corner (x : ι → G) (hx : x ∈ R.set) : (R.shape d).Obj :=
  (R.spec d).corner (SubLine.mk d x hx)

/-- Region probe category. -/
abbrev cat (T : DGCat) := R.shape d ⤇ T

/-- Inclusion respects relation. -/
lemma admits : (R.spec d).Admits (Probe.spec G d) (SubLine.inc d R.set) := by
  apply KillSpec.admits_of_rel
  rintro _ ⟨x,hx,i,h,hh,rfl⟩
  rw [ks, Cube.map_tot]
  exact ⟨x,i,h,hh,rfl⟩

/-- Region inclusion. -/
abbrev inclusion : (R.shape d).Hom (Probe.shape G d) := (R.admits d).map

lemma inclusion_corner (x : ι → G) (hx : x ∈ R.set) :
    (R.inclusion d).obj (R.corner d x hx) = Probe.corner d x :=
  (R.admits d).map_corner (SubLine.mk d x hx)

/-- Restrict probes to a region. -/
abbrev res (T : DGCat) : Strict (Probe.cat G d T) (R.cat d T) := (R.inclusion d).pull T

variable {R d} {T : DGCat}

/-- Constructor from enhanced functor. -/
abbrev ofKS (F : Enh (cpx (SubLine d R.set)) T)
    (p : ∀ x hx i h (hh : 0 ≤ h), IsZero (F.ob (R.ks d x hx i hh))) :
    Diag (R.shape d) T :=
  (R.spec d).lift F (by rintro _ ⟨_,_,_,_,hh,rfl⟩; exact p _ _ _ _ hh)

/-- Evaluated line functor. -/
abbrev lines (f : Diag (R.shape d) T) : SubLine d R.set ⥤ T.Obj := (R.spec d).run f

lemma lines_ofKS (F : Enh (cpx (SubLine d R.set)) T) (p) :
    lines (R := R) (ofKS F p) = cpx.ι _ ⋙ F.h := (R.spec d).run_lift ..

variable (R d) in
lemma lines_res (f : Diag (Probe.shape G d) T) :
    lines ((R.res d T).obj f) = SubLine.inc d R.set ⋙ Probe.lines f :=
  (R.admits d).run_pull f

end Region


/-- Region extension theorem (seam). -/
class RegionAPI : Prop where
  equivalence {ι : Type} [Finite ι] (R : Region ι ℚ) (d : ι → ℕ)
    (T : DGCat.{0}) [Stable T] : (R.res d T).h.IsEquivalence

namespace Region

variable [RegionAPI] [Finite ι] {R : Region ι ℚ} {d : ι → ℕ}
  {T : DGCat.{0}} [Stable T]

lemma exists_extension (f : Diag (R.shape d) T) :
    ∃ F : Diag (Probe.shape ℚ d) T, Nonempty ((R.res d T).obj F ≅ f) := by
  let := RegionAPI.equivalence R d T
  exact ⟨_, ⟨(R.res d T).h.objObjPreimageIso f⟩⟩

lemma exists_extension_lines (f : Diag (R.shape d) T) :
    ∃ F : Diag (Probe.shape ℚ d) T, Nonempty (SubLine.inc d R.set ⋙ Probe.lines F ≅ lines f) := by
  obtain ⟨F,⟨e⟩⟩ := exists_extension f
  use F
  rw [← R.lines_res d F]
  exact ⟨((R.spec d).screen T).flip.mapIso e⟩

end Region
end OAI.NumberTheory.Langlands.Probe
