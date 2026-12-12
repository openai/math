module

public import Mathlib.AlgebraicGeometry.Restrict
public import OAI.NumberTheory.Transcendence.Geo.Proj.LinePull
public import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf

/-!
# Line bundles on schemes

Use `L : X.Line`. All the `OAI.NumberTheory.Transcendence.LineBundle` API applies.
In particular, `L.RegAt x s`, `L.RegOn U s`, `L.Reg s` predicate
regularity of `s : X.Raw` as a section of `L`.

* `f.lineMap` is pullback, affine or otherwise; `h.pull` on proofs of regularity.
* `L.Isomorphic M` means `∃ u : X.Rawˣ, X.principalLine u * L = M`;
  multiplication by such a `u` is the isomorphism from `L` to `M`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry

variable {X Y Z : Scheme.{0}}

namespace AlgebraicGeometry.Scheme

abbrev Line (X : Scheme.{0}) := LineBundle X.𝒪

/-- Synonym to make the `X.Raw` type explicit. -/
abbrev principalLine (X : Scheme.{0}) : X.Rawˣ →* X.Line :=
  LineBundle.principal X.𝒪

theorem reg_principalLine (X : Scheme.{0}) (u : X.Rawˣ) : (X.principalLine u).Reg u.val :=
  LineBundle.reg_principal X.𝒪 u

theorem RegAt.line {x : X} {s : X.Raw} (h : X.RegAt x s) : (1 : X.Line).RegAt x s :=
  h.to𝒪

theorem RegOn.line {U} {s : X.Raw} (h : X.RegOn U s) : (1 : X.Line).RegOn U s :=
  h.to𝒪

namespace Hom

def lineMap (f : X ⟶ Y) : Y.Line →* X.Line :=
  f.map𝒪.lineMap

@[simp]
theorem id_lineMap (X : Scheme.{0}) :
    (𝟙 X : X ⟶ X).lineMap = MonoidHom.id _ :=
  (congrArg RingSh.Map.lineMap (map𝒪_id (X := X))).trans
    (RingSh.Map.topId_lineMap (R := X.𝒪))

@[simp]
theorem comp_lineMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).lineMap = f.lineMap.comp g.lineMap :=
  (congrArg RingSh.Map.lineMap (f.map𝒪_comp g)).trans
    (RingSh.Map.topComp_lineMap f.map𝒪 g.map𝒪)

theorem lineMap_principalLine (f : X ⟶ Y) (u : Y.Rawˣ) :
    f.lineMap (Y.principalLine u) =
      X.principalLine (Units.map f.rawMap.toMonoidHom u) :=
  f.map𝒪.lineMap_principal u

end Hom

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {L M : X.Line} {s t : X.Raw} {u : X.Rawˣ} {x : X} {U : Set X}

theorem RegAt.scheme (h : (1 : X.Line).RegAt x s) : X.RegAt x s :=
  X.regAt_𝒪.mp h

theorem RegOn.scheme (h : (1 : X.Line).RegOn U s) : X.RegOn U s :=
  X.regOn_𝒪.mp h

theorem RegAt.frame_iff' (hu : L.RegAt x u.val) :
    L.RegAt x s ↔ X.RegAt x (↑(u⁻¹) * s) :=
  hu.frame_iff.trans X.regAt_𝒪

theorem RegOn.frame_iff' (hu : L.RegOn U u.val) :
    L.RegOn U s ↔ X.RegOn U (↑(u⁻¹) * s) :=
  ⟨fun h _ hx => (hu hx).frame_iff'.mp (h hx),
    fun h _ hx => (hu hx).frame_iff'.mpr (h _ hx)⟩

theorem RegAt.left_mul' (hs : L.RegAt x s) (ht : X.RegAt x t) :
    L.RegAt x (t * s) :=
  hs.left_mul ht.to𝒪

theorem RegOn.left_mul' (hs : L.RegOn U s) (ht : X.RegOn U t) :
    L.RegOn U (t * s) :=
  hs.left_mul ht.to𝒪

theorem Reg.left_mul' (hs : L.Reg s) (ht : ∀ x, X.RegAt x t) :
    L.Reg (t * s) :=
  hs.left_mul fun x => (ht x).to𝒪

theorem isomorphic_iff :
    L.Isomorphic M ↔ ∃ u, X.principalLine u * L = M :=
  Iff.rfl

theorem Reg.eq_principalLine (h : L.Reg u.val) : L = X.principalLine u :=
  h.eq_principal

@[simp] theorem reg_principalLine_mul :
    (X.principalLine u * L).Reg (u.val * s) ↔ L.Reg s :=
  reg_principal_mul

theorem exists_frame' (L : X.Line) (x : X) :
    ∃ u : X.Rawˣ, L.RegAt x u.val :=
  L.exists_frame x

theorem RegAt.mem_unitOpen (h : L.RegAt x s) : x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  ⟨Scheme.isUnit_of_mem_unitOpen,
    fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

theorem Reg.mem_unitOpen (h : L.Reg s) : x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  (h x).mem_unitOpen

end

section

variable (f : X ⟶ Y) {L M : Y.Line} {s : Y.Raw} {U : Set Y}

theorem RegAt.pull (x : X) (h : L.RegAt (f x) s) :
    (f.lineMap L).RegAt x (f.rawMap s) :=
  f.map𝒪.regAt_lineMap h

theorem RegOn.pull (h : L.RegOn U s) :
    (f.lineMap L).RegOn (f ⁻¹' U) (f.rawMap s) :=
  f.map𝒪.regOn_lineMap h

theorem Reg.pull (h : L.Reg s) : (f.lineMap L).Reg (f.rawMap s) :=
  f.map𝒪.reg_lineMap h

theorem Isomorphic.pull (h : L.Isomorphic M) :
    (f.lineMap L).Isomorphic (f.lineMap M) :=
  f.map𝒪.isomorphic_lineMap h

theorem Reg.preimage_unitOpen (h : L.Reg s) :
    f ⁻¹ᵁ Y.unitOpen s = X.unitOpen (f.rawMap s) := by
  ext x
  change f x ∈ Y.unitOpen s ↔ x ∈ X.unitOpen (f.rawMap s)
  rw [h.mem_unitOpen, (h.pull f).mem_unitOpen, f.isUnit_rawMap]

variable [IsOpenImmersion f]

theorem regAt_pull_iff (x : X) :
    (f.lineMap L).RegAt x (f.rawMap s) ↔ L.RegAt (f x) s := by
  obtain ⟨u, hu⟩ : ∃ u : Y.Rawˣ, L.RegAt (f x) u.val := L.exists_frame (f x)
  have hv : (f.lineMap L).RegAt x (Units.map f.rawMap.toMonoidHom u).val := hu.pull f x
  rw [hv.frame_iff', hu.frame_iff', ← map_inv, ← f.regAt_rawMap_iff, map_mul]
  rfl

theorem reg_pull_iff :
    (f.lineMap L).Reg (f.rawMap s) ↔ L.RegOn (Set.range f) s := by
  simp [Reg, RegOn, regAt_pull_iff]

theorem exists_of_reg_pull {t : X.Raw} (h : (f.lineMap L).Reg t) :
    ∃ s, L.RegOn (Set.range f) s ∧ f.rawMap s = t := by
  obtain ⟨s, rfl⟩ := f.rawMap_surjective t
  exact ⟨s, (reg_pull_iff f).mp h, rfl⟩

end

variable {L M : X.Line}

theorem reg_pull_ι {s : X.Raw} (U : X.Opens) :
    (U.ι.lineMap L).Reg (U.ι.rawMap s) ↔ L.RegOn U s := by
  rw [reg_pull_iff, U.range_ι]

theorem RegOn.pull_ι {U : X.Opens} {s : X.Raw} (h : L.RegOn U s) :
    (U.ι.lineMap L).Reg (U.ι.rawMap s) :=
  (reg_pull_ι U).mpr h

theorem ext_pull (h : ∀ x : X, ∃ (Y : Scheme.{0}) (f : Y ⟶ X),
    IsOpenImmersion f ∧ x ∈ Set.range f ∧ f.lineMap L = f.lineMap M) : L = M := by
  apply ext
  intro x s
  obtain ⟨_, f, _, ⟨y, rfl⟩, he⟩ := h x
  rw [← regAt_pull_iff, ← regAt_pull_iff f y (L := M), he]

end OAI.NumberTheory.Transcendence.LineBundle
