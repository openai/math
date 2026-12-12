module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# O(1) on projective space, and the universal property

* `PSpace.O1`, `PSpace.X`: the tautological quotient and its sections.
* `PSpace.HasCoords f s`: a morphism `f : T ⟶ PSpace ι` has homogeneous coordinates
  `s : ι → T.Raw`, meaning these agree with the pullbacks of `PSpace.X` up to scalar.
  This predicate does *not* mention the line bundle. It implies existence of a unique
  `L : T.Line` such that all the `s` are regular as sections of `L`; then `L` is
  isomorphic to the pullback of O(1).
* For `h : L.Generates s` we have `h.hom` with `h.hasCoords`; this is the unique
  morphism with these coordinates.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {T T' : Scheme.{0}} {ι κ : Type} {L M : T.Line} {s t : ι → T.Raw}

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {σ τ : Type*}

/-- A family of generating global sections. -/
structure Generates (L : T.Line) (s : σ → T.Raw) : Prop where
  reg (i : σ) : L.Reg (s i)
  exists_isUnit (x : T) : ∃ i, IsUnit (s i x)

namespace Generates

variable {v : σ → T.Raw}

theorem exists_mem_unitOpen (h : L.Generates v) (x : T) :
    ∃ i, x ∈ T.unitOpen (v i) :=
  let ⟨i, hi⟩ := h.exists_isUnit x
  ⟨i, (h.reg i).mem_unitOpen.mpr hi⟩

theorem iSup_unitOpen (h : L.Generates v) :
    ⨆ i, T.unitOpen (v i) = ⊤ :=
  top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (h.exists_mem_unitOpen x)

theorem pull (h : L.Generates v) (p : T' ⟶ T) :
    (p.lineMap L).Generates (fun i => p.rawMap (v i)) :=
  ⟨fun i => (h.reg i).pull p, fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit (p x)
    ⟨i, hi.map (p.mapOs x)⟩⟩

theorem unique (h : L.Generates v) (hr : ∀ i, M.Reg (v i)) : L = M :=
  ext_unit fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨v i, h.reg i x, hr i x, hi⟩

theorem mul (h : L.Generates v) {w : τ → T.Raw} (h' : M.Generates w) :
    (L * M).Generates (fun ij : σ × τ => v ij.1 * w ij.2) :=
  ⟨fun _ => (h.reg _).mul (h'.reg _), fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    let ⟨j, hj⟩ := h'.exists_isUnit x
    ⟨(i, j), hi.mul hj⟩⟩

theorem pow (h : L.Generates v) (n : ℕ) :
    (L ^ n).Generates (fun i => v i ^ n) :=
  ⟨fun i => (h.reg i).pow n, fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨i, hi.pow n⟩⟩

theorem scale (h : L.Generates v) (u : T.Rawˣ) :
    (T.principalLine u * L).Generates (fun i => u.val * v i) :=
  ⟨fun i => reg_principalLine_mul.mpr (h.reg i), fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨i, (Pi.isUnit_iff.mp u.isUnit x).mul hi⟩⟩

theorem cancel {a b : T.Raw} (h : L.Generates v) (e : ∀ i, a * v i = b * v i) :
    a = b := by
  funext x
  obtain ⟨i, hi⟩ := h.exists_isUnit x
  exact hi.mul_left_inj.mp (congrFun (e i) x)

end Generates
end
end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

open LineBundle

/-- The standard coordinate sections of O(1). To give them as Raw sections,
we need an identification on each stalk; we use an arbitrary standard chart
containing the point. -/
def X (i : ι) : (PSpace ι).Raw :=
  fun x => (PSpace ι).germOs _ x (exists_mem_chart x).choose_spec (ratio _ i)

theorem isUnit_X (i : ι) (x : PSpace ι) :
    IsUnit (X i x) ↔ x ∈ chart i :=
  isUnit_germ_ratio ..

theorem X_mul_ratio (i j : ι) (x : PSpace ι) (hi : x ∈ chart i) :
    X i x * (PSpace ι).germOs _ x hi (ratio i j) = X j x :=
  germ_ratio_mul ..

private theorem unitize_X {i : ι} {x : PSpace ι} (hi : x ∈ chart i) :
    (unitize (X i)).val x = X i x :=
  unitize_apply ((isUnit_X i x).mpr hi)

private theorem regAt_ratio_X (i j : ι) (x : PSpace ι) (hi : x ∈ chart i) :
    (PSpace ι).RegAt x (↑(unitize (X i))⁻¹ * X j) := by
  refine ⟨_, hi, ratio i j, fun y hy => ?_⟩
  rw [Pi.mul_apply, ← X_mul_ratio i j y hy, ← mul_assoc]
  have h : ((unitize (X i))⁻¹).val y * X i y = 1 := by
    simpa only [Pi.mul_apply, Pi.one_apply, unitize_X hy] using
      congrFun (unitize (X i)).inv_mul y
  rw [h, one_mul]

private def Xatlas (ι : Type) : LineBundle.Atlas (PSpace ι).𝒪 where
  Frame x u := ∃ i, x ∈ chart i ∧ u = unitize (X i)
  eventually := by
    rintro _ _ ⟨i, hi, rfl⟩
    filter_upwards [(chart i).isOpen.mem_nhds hi] with _ hy using ⟨i, hy, rfl⟩
  cover x :=
    let ⟨i, hi⟩ := exists_mem_chart x
    ⟨_, i, hi, rfl⟩
  compat := by
    rintro x _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    apply Scheme.RegAt.to𝒪
    apply (regAt_ratio_X i j x hi).congr
    filter_upwards [(chart j).isOpen.mem_nhds hj] with y hy
    rw [Pi.mul_apply, Pi.mul_apply, unitize_X hy]

/-- The tautological quotient line bundle. -/
def O1 (ι : Type) : (PSpace ι).Line := (Xatlas ι).line

theorem reg_X (i : ι) : (O1 ι).Reg (X i) := by
  intro x
  obtain ⟨j, hj⟩ := exists_mem_chart x
  have h : (O1 ι).RegAt x (↑(unitize (X j)) : (PSpace ι).Raw) :=
    (Xatlas ι).regAt_line ⟨j, hj, rfl⟩
  exact h.frame_iff'.mpr (regAt_ratio_X j i x hj)

@[simp]
theorem unitOpen_X (i : ι) : (PSpace ι).unitOpen (X i) = chart i := by
  refine SetLike.ext fun x => ?_
  rw [(reg_X i).mem_unitOpen, isUnit_X]

theorem generates_X (ι : Type) : (O1 ι).Generates X where
  reg := reg_X
  exists_isUnit x := by
    simp only [isUnit_X]
    exact exists_mem_chart x

theorem generates_pull_X (f : T ⟶ PSpace ι) :
    (f.lineMap (O1 ι)).Generates (fun i => f.rawMap (X i)) :=
  (generates_X ι).pull f

/-- Homogeneous coordinates for a morphism. -/
@[expose]
def HasCoords (f : T ⟶ PSpace ι) (s : ι → T.Raw) : Prop :=
  ∃ u : T.Rawˣ, ∀ i, u.val * f.rawMap (X i) = s i

theorem hasCoords_X : HasCoords (𝟙 (PSpace ι)) X :=
  ⟨1, fun i => by simp⟩

theorem hasCoords_pull_X (f : T ⟶ PSpace ι) :
    HasCoords f (fun i => f.rawMap (X i)) :=
  ⟨1, fun i => by rw [Units.val_one, one_mul]⟩

variable {f g : T ⟶ PSpace ι}

namespace HasCoords

/-- The scalar in the definition of `HasCoords`, unique. -/
def unit (h : HasCoords f s) : T.Rawˣ := h.choose

theorem unit_mul (h : HasCoords f s) (i : ι) :
    h.unit.val * f.rawMap (X i) = s i :=
  h.choose_spec i

theorem unit_unique (h : HasCoords f s) {u : T.Rawˣ}
    (hu : ∀ i, u.val * f.rawMap (X i) = s i) : u = h.unit :=
  Units.ext ((generates_pull_X f).cancel fun i => (hu i).trans (h.unit_mul i).symm)

/-- The line bundle of the sections. -/
@[expose]
def line (h : HasCoords f s) : T.Line :=
  T.principalLine h.unit * f.lineMap (O1 ι)

theorem generates (h : HasCoords f s) : h.line.Generates s := by
  have := (generates_pull_X f).scale h.unit
  simp_rw [unit_mul] at this
  exact this

theorem line_eq (h : HasCoords f s) (hr : ∀ i, L.Reg (s i)) :
    h.line = L :=
  h.generates.unique hr

theorem lineMap_isomorphic (h : HasCoords f s) (hr : ∀ i, L.Reg (s i)) :
    (f.lineMap (O1 ι)).Isomorphic L :=
  ⟨h.unit, h.line_eq hr⟩

theorem exists_isUnit (h : HasCoords f s) (x : T) : ∃ i, IsUnit (s i x) :=
  h.generates.exists_isUnit x

theorem preimage_chart (h : HasCoords f s) (i : ι) :
    f ⁻¹ᵁ chart i = T.unitOpen (s i) := by
  rw [← unitOpen_X, (reg_X i).preimage_unitOpen, ← h.unit_mul, T.unitOpen_mul,
    T.unitOpen_coe_unit, top_inf_eq]

theorem mem_chart (h : HasCoords f s) (i : ι) (x : T) :
    f x ∈ chart i ↔ IsUnit (s i x) := by
  rw [← f.mem_preimage, h.preimage_chart, (h.generates.reg i).mem_unitOpen]

theorem mul_germ_ratio (h : HasCoords f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * f.mapOs x ((PSpace ι).germOs _ _ hx (ratio i j)) = s j x := by
  rw [← h.unit_mul i, ← h.unit_mul j, Pi.mul_apply, Pi.mul_apply, f.rawMap_apply,
    f.rawMap_apply, mul_assoc, ← map_mul, X_mul_ratio]

theorem mul_app_ratio (h : HasCoords f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * T.germOs _ x hx (f.app _ (ratio i j)) = s j x := by
  rw [← f.mapOs_germOs]
  exact h.mul_germ_ratio ..

theorem mul_appLE_ratio (h : HasCoords f s) (i j : ι) {U : T.Opens}
    (hU : U ≤ f ⁻¹ᵁ chart i) (x : T) (hx : x ∈ U) :
    s i x * T.germOs U x hx (f.appLE _ _ hU (ratio i j)) = s j x := by
  exact (congrArg (s i x * ·) (T.germOs_res (homOfLE hU) x hx _)).trans
    (h.mul_app_ratio i j x _)

theorem comp (h : HasCoords f s) (p : T' ⟶ T) :
    HasCoords (p ≫ f) (fun i => p.rawMap (s i)) :=
  ⟨Units.map p.rawMap.toMonoidHom h.unit, fun i => by
    dsimp only
    rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, ← h.unit_mul i, map_mul]; rfl⟩

theorem scale (h : HasCoords f s) (u : T.Rawˣ) :
    HasCoords f (fun i => u.val * s i) :=
  ⟨u * h.unit, fun i => by rw [Units.val_mul, mul_assoc, h.unit_mul]⟩

theorem scale_of (h : HasCoords f s) (u : T.Rawˣ)
    (hu : ∀ i, u.val * s i = t i) : HasCoords f t := by
  rw [← funext hu]
  exact h.scale u

theorem exists_scale (hs : HasCoords f s) (ht : HasCoords f t) :
    ∃ u : T.Rawˣ, ∀ i, u.val * s i = t i :=
  ⟨ht.unit * hs.unit⁻¹, fun i => by
    rw [Units.val_mul, mul_assoc, ← hs.unit_mul i, Units.inv_mul_cancel_left, ht.unit_mul]⟩

theorem cross (hs : HasCoords f s) (ht : HasCoords f t) (i j : ι) :
    s i * t j = s j * t i := by
  obtain ⟨_, hu⟩ := hs.exists_scale ht
  rw [← hu, ← hu]
  ac_rfl

theorem of_cross (hs : HasCoords f s) (ht : ∀ x : T, ∃ i, IsUnit (t i x))
    (h : ∀ i j, s i * t j = s j * t i) : HasCoords f t := by
  have (x : T) : ∃ a, ∀ i, a * s i x = t i x := by
    obtain ⟨j, hj⟩ := hs.exists_isUnit x
    obtain ⟨a, ha⟩ := MulAction.surjective hj.unit (t j x)
    change s j x * a = _ at ha
    refine ⟨a, fun i => hj.mul_right_inj.mp ?_⟩
    rw [← mul_assoc, ha, mul_comm]
    exact congrFun (h i j) x
  choose a ha using this
  have hu : IsUnit a := Pi.isUnit_iff.mpr fun x => by
    obtain ⟨i, hi⟩ := ht x
    rw [← ha] at hi
    exact isUnit_of_mul_isUnit_left hi
  exact hs.scale_of hu.unit (fun i => funext fun x => ha x i)

private theorem unique_unit (hf : HasCoords f s) (hg : HasCoords g s) (i : ι)
    (hi : IsUnit (s i)) : f = g := by
  have hf' : ⊤ ≤ f ⁻¹ᵁ chart i := by
    rw [hf.preimage_chart, Scheme.unitOpen_eq_top.mpr hi]
  have hg' : ⊤ ≤ g ⁻¹ᵁ chart i := by
    rw [hg.preimage_chart, Scheme.unitOpen_eq_top.mpr hi]
  apply hom_ext_chart i hf' hg'
  intro j _
  apply T.germOs_ext
  intro x hx
  exact (Pi.isUnit_iff.mp hi x).mul_right_inj.mp
    ((hf.mul_appLE_ratio i j hf' x hx).trans (hg.mul_appLE_ratio i j hg' x hx).symm)

private theorem unitOpen_isUnit (v : T.Raw) :
    IsUnit ((T.unitOpen v).ι.rawMap v) :=
  Pi.isUnit_iff.mpr fun x =>
    (Scheme.isUnit_of_mem_unitOpen x.property).map ((T.unitOpen v).ι.mapOs x)

theorem unique (hf : HasCoords f s) (hg : HasCoords g s) : f = g := by
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain ⟨i, hi⟩ := hf.generates.exists_mem_unitOpen x
  exact ⟨_, hi, (hf.comp _).unique_unit (hg.comp _) i (unitOpen_isUnit _)⟩

theorem eq_iff (hf : HasCoords f s) (hg : HasCoords g t) :
    f = g ↔ ∃ u : T.Rawˣ, ∀ i, u.val * s i = t i := by
  constructor
  · rintro rfl
    exact hf.exists_scale hg
  · rintro ⟨u, hu⟩
    exact (hf.scale_of u hu).unique hg

theorem eq_iff_cross (hf : HasCoords f s) (hg : HasCoords g t) :
    f = g ↔ ∀ i j, s i * t j = s j * t i := by
  constructor
  · rintro rfl
    exact hf.cross hg
  · intro h
    exact (hf.of_cross hg.exists_isUnit h).unique hg

theorem of_local (h : ∀ x : T, ∃ (Z : Scheme.{0}) (p : Z ⟶ T),
      IsOpenImmersion p ∧ x ∈ Set.range p ∧
      HasCoords (p ≫ f) (fun i => p.rawMap (s i))) :
    HasCoords f s := by
  apply (hasCoords_pull_X f).of_cross
  · intro x
    obtain ⟨_, p, _, ⟨y, rfl⟩, hp⟩ := h x
    obtain ⟨i, hi⟩ := hp.exists_isUnit y
    exact ⟨i, (p.isUnit_rawMap ..).mp hi⟩
  · intro i j
    funext x
    obtain ⟨_, p, _, ⟨y, rfl⟩, hp⟩ := h x
    apply (p.bijective_mapOs y).injective
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul]
    exact congrFun (((hasCoords_pull_X f).comp p).cross hp i j) y

theorem of_mul_appLE_ratio (i : ι) (hi : ⊤ ≤ f ⁻¹ᵁ chart i) (h : IsUnit (s i))
    (e : ∀ j, j ≠ i → ∀ x, s i x * T.germOs ⊤ x trivial (f.appLE _ _ hi (ratio i j)) = s j x) :
    HasCoords f s := by
  have hf := hasCoords_pull_X f
  have hu : IsUnit (f.rawMap (X i)) := Scheme.unitOpen_eq_top.mp (by
    rw [← hf.preimage_chart i]; exact top_le_iff.mp hi)
  let u := h.unit * hu.unit⁻¹
  have hui : u.val * f.rawMap (X i) = s i := by
    change (_ * _) * hu.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
    rfl
  refine ⟨u, fun j => ?_⟩
  by_cases hj : j = i
  · rwa [hj]
  funext x
  rw [Pi.mul_apply, ← hf.mul_appLE_ratio i j hi x trivial, ← mul_assoc,
    ← Pi.mul_apply, hui, e j hj x]

end HasCoords

theorem exists_hom_unit (hs : ∀ i, L.Reg (s i)) (i : ι) (hi : IsUnit (s i)) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  have h : L.Reg (↑hi.unit : T.Raw) := by simpa using hs i
  have h' (j : ι) : T.RegOn (⊤ : T.Opens) (↑(hi.unit⁻¹) * s j) :=
    (h.regOn _).frame_iff'.mp ((hs j).regOn _)
  obtain ⟨f, hf, e⟩ := exists_hom_chart i (fun j => (h' j).sectionOf)
  refine ⟨f, HasCoords.of_mul_appLE_ratio i hf hi (fun j hj x => ?_)⟩
  erw [e ⟨j, hj⟩, Scheme.RegOn.germOs_sectionOf]
  exact congrFun (Units.mul_inv_cancel_left hi.unit (s j)) x

open Limits in
theorem exists_hom_of_cover (𝒰 : T.OpenCover)
    (h : ∀ i, ∃ f : 𝒰.X i ⟶ PSpace ι, HasCoords f (fun j => (𝒰.f i).rawMap (s j))) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  choose f hf using h
  have e (a b) : pullback.fst (𝒰.f a) (𝒰.f b) ≫ f a =
      pullback.snd (𝒰.f a) (𝒰.f b) ≫ f b := by
    have h₁ := (hf a).comp (pullback.fst (𝒰.f a) (𝒰.f b))
    have h₂ := (hf b).comp (pullback.snd (𝒰.f a) (𝒰.f b))
    simp only [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, pullback.condition] at h₁ h₂
    exact h₁.unique h₂
  refine ⟨𝒰.glueMorphisms f e, HasCoords.of_local fun x =>
    ⟨_, _, inferInstance, 𝒰.covers x, ?_⟩⟩
  rw [𝒰.ι_glueMorphisms]
  exact hf _

theorem exists_hom (h : L.Generates s) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  let 𝒰 := T.openCoverOfIsOpenCover _ h.iSup_unitOpen
  exact exists_hom_of_cover 𝒰 fun i =>
    exists_hom_unit (h.pull (𝒰.f i)).reg i (HasCoords.unitOpen_isUnit _)

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle.Generates

variable (h : L.Generates s)
include h

/-- The morphism associated to a family of generating sections. -/
def hom : T ⟶ PSpace ι := (PSpace.exists_hom h).choose

theorem hasCoords : PSpace.HasCoords h.hom s :=
  (PSpace.exists_hom h).choose_spec

theorem hom_eq_iff (f : T ⟶ PSpace ι) :
    h.hom = f ↔ PSpace.HasCoords f s :=
  ⟨fun e => e ▸ h.hasCoords, h.hasCoords.unique⟩

theorem hom_lineMap : (h.hom.lineMap (PSpace.O1 ι)).Isomorphic L :=
  h.hasCoords.lineMap_isomorphic h.reg

theorem preimage_chart (i : ι) :
    h.hom ⁻¹ᵁ PSpace.chart i = T.unitOpen (s i) :=
  h.hasCoords.preimage_chart i

@[simp] theorem pull_hom (p : T' ⟶ T) :
    (h.pull p).hom = p ≫ h.hom :=
  (h.pull p).hasCoords.unique (h.hasCoords.comp p)

@[simp] theorem scale_hom (u : T.Rawˣ) :
    (h.scale u).hom = h.hom :=
  (h.scale u).hasCoords.unique (h.hasCoords.scale u)

end OAI.NumberTheory.Transcendence.LineBundle.Generates

namespace AlgebraicGeometry.PSpace

@[simp] theorem generates_X_hom : (generates_X ι).hom = 𝟙 (PSpace ι) :=
  (generates_X ι).hasCoords.unique hasCoords_X

@[simp] theorem generates_pull_X_hom (f : T ⟶ PSpace ι) :
    (generates_pull_X f).hom = f :=
  (generates_pull_X f).hasCoords.unique (hasCoords_pull_X f)

theorem universal (h : L.Generates s) :
    ∃! p : (T ⟶ PSpace ι) × T.Rawˣ,
      T.principalLine p.2 * p.1.lineMap (O1 ι) = L ∧
      ∀ i, p.2.val * p.1.rawMap (X i) = s i := by
  refine ⟨⟨h.hom, h.hasCoords.unit⟩, ⟨h.hasCoords.line_eq h.reg, h.hasCoords.unit_mul⟩, ?_⟩
  rintro ⟨f, u⟩ ⟨-, e⟩
  obtain rfl := h.hasCoords.unique (g := f) ⟨u, e⟩
  exact Prod.ext rfl (h.hasCoords.unit_unique e)

/-! ### Relative projective space -/

open Limits
variable (S : Scheme.{0})

/-- Relative O(1). -/
abbrev relO1 (ι : Type) : (S ⨯ PSpace ι).Line :=
  (prod.snd : S ⨯ PSpace ι ⟶ _).lineMap (O1 ι)

/-- Relative coordinate sections. -/
abbrev relX (i : ι) : (S ⨯ PSpace ι).Raw :=
  (prod.snd : S ⨯ PSpace ι ⟶ _).rawMap (X i)

theorem reg_relX (i : ι) : (relO1 S ι).Reg (relX S i) :=
  (reg_X i).pull _

theorem hasCoords_relX : HasCoords prod.snd (relX S (ι := ι)) :=
  hasCoords_pull_X _

theorem generates_relX (ι : Type) : (relO1 S ι).Generates (relX S) :=
  generates_pull_X _

@[simp] theorem unitOpen_relX (i : ι) :
    (S ⨯ PSpace ι).unitOpen (relX S i) = relChart S i :=
  ((hasCoords_relX S).preimage_chart i).symm

theorem isUnit_relX (i : ι) (x : ↥(S ⨯ PSpace ι)) :
    IsUnit (relX S i x) ↔ x ∈ relChart S i :=
  ((hasCoords_relX S).mem_chart i x).symm

theorem relX_mul_relRatio (i j : ι) (x : ↥(S ⨯ PSpace ι)) (hi : x ∈ relChart S i) :
    relX S i x * (S ⨯ PSpace ι).germOs _ x hi (relRatio S i j) = relX S j x :=
  (hasCoords_relX S).mul_app_ratio i j x hi

variable {S}

theorem rawMap_relX (f : T ⟶ S ⨯ PSpace ι) (i : ι) :
    f.rawMap (relX S i) = (f ≫ prod.snd).rawMap (X i) := by
  rw [Scheme.Hom.comp_rawMap]; rfl

theorem lineMap_relO1 (f : T ⟶ S ⨯ PSpace ι) :
    f.lineMap (relO1 S ι) = (f ≫ prod.snd).lineMap (O1 ι) := by
  rw [Scheme.Hom.comp_lineMap]; rfl

@[simp] theorem prod_lift_rawMap_relX (a : T ⟶ S) (f : T ⟶ PSpace ι) (i : ι) :
    (prod.lift a f).rawMap (relX S i) = f.rawMap (X i) := by
  rw [rawMap_relX, prod.lift_snd]

@[simp] theorem prod_lift_lineMap_relO1 (a : T ⟶ S) (f : T ⟶ PSpace ι) :
    (prod.lift a f).lineMap (relO1 S ι) = f.lineMap (O1 ι) := by
  rw [lineMap_relO1, prod.lift_snd]

end AlgebraicGeometry.PSpace
