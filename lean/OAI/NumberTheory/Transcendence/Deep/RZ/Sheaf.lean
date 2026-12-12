module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Local

/-!
# The structure sheaf on the Riemann–Zariski space

On any space `X` over `RZ K`, we give the concrete ring sheaf `RZ.sheaf` with stalks
the corresponding valuation rings: sections are locally constant as functions into `K`.
By the stalks description this equals the pullback of the corresponding sheaf on `RZ K`,
or on any through-space. We construct the natural map of ring sheaves along field maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

open Set Filter Topology TopologicalSpace

variable {K L M : Type} [Field K] [Field L] [Field M]
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

section
variable (r : C(X, RZ K))

open Classical in
/-- Constant rational function, extended by zero off its regular locus. -/
def ratSec (a : K) (x : X) : (r x).1 :=
  if h : a ∈ (r x).1 then ⟨a, h⟩ else 0

theorem ratSec_val {a : K} {x : X} (h : a ∈ (r x).1) :
    (ratSec r a x : K) = a := by rw [ratSec, dite_eq_left h]

theorem eventually_ratSec {a : K} {x : X} (h : a ∈ (r x).1) :
    ∀ᶠ y in 𝓝 x, (ratSec r a y : K) = a :=
  have hh : ∀ᶠ y in 𝓝 x, a ∈ (r y).1 := ((isOpen_basic a).preimage r.continuous).mem_nhds h
  hh.mono fun _ hy => ratSec_val r hy

def sheafData : RingSh.GermData (fun x => (r x).1) where
  RegAt x s := ∀ᶠ y in 𝓝 x, (s y : K) = s x
  congr h hh :=
    (h.and hh).mono fun y hy => by rw [← hh.self_of_nhds, ← hy.2, hy.1]
  eventually h :=
    (h.and h.eventually_nhds).mono fun y hy => hy.2.mono fun _ hz => hz.trans hy.1.symm
  exists_regAt v :=
    ⟨ratSec r v, (eventually_ratSec r v.2).mono fun _ hy => hy.trans (ratSec_val r v.2).symm,
      Subtype.ext (ratSec_val r v.2)⟩
  local_eq h h' e := (h.and h').mono fun _ hy => Subtype.ext (by rw [hy.1, hy.2, e])
  zero := .of_forall fun _ => rfl
  one := .of_forall fun _ => rfl
  add h h' := (h.and h').mono fun _ hy => congrArg₂ (· + ·) hy.1 hy.2
  neg h := h.mono fun _ hy => congrArg (- ·) hy
  mul h h' := (h.and h').mono fun _ hy => congrArg₂ (· * ·) hy.1 hy.2

/-- The structure sheaf on a space over `RZ K`. -/
abbrev sheaf : RingSh (TopSite X) :=
  { (sheafData r).ringSh with stalk := fun x => (r x).1, instCommRing := fun _ => inferInstance }

theorem regAt_iff {s : ∀ x, (r x).1} {x : X} :
    (sheaf r).RegAt x s ↔ ∀ᶠ y in 𝓝 x, (s y : K) = s x :=
  (sheafData r).regAt_ringSh

theorem regAt_ratSec {a : K} {x : X} (h : a ∈ (r x).1) :
    (sheaf r).RegAt x (ratSec r a) :=
  (regAt_iff r).mpr ((eventually_ratSec r h).mono fun _ hy => hy.trans (ratSec_val r h).symm)

theorem global_iff {s : ∀ x, (r x).1} :
    (sheaf r).sheets.Global s ↔ IsLocallyConstant (fun x => (s x : K)) := by
  rw [Sheets.global_iff_regAt, IsLocallyConstant.iff_eventually_eq]
  exact forall_congr' fun _ => regAt_iff r

theorem global_const (a : K) (h : ∀ x, a ∈ (r x).1) :
    (sheaf r).sheets.Global (fun x => ⟨a, h x⟩) :=
  Sheets.global_of_regAt fun _ => (regAt_iff r).mpr (.of_forall fun _ => rfl)

theorem section_eq [PreconnectedSpace X] (s : (sheaf r).Sections) (x y : X) :
    (s x ()).1 = (s y ()).1 :=
  ((global_iff r).mp s.isGlobal).apply_eq_of_preconnectedSpace x y

def sectionsOfRegular (U : Set (RZ K)) (h : ∀ x, r x ∈ U) :
    regular U →+* (sheaf r).Sections where
  toFun a := (sheaf r).sheets.mkGlobal _ (global_const r a (fun x => a.2 (r x) (h x)))
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem sectionsOfRegular_apply (U : Set (RZ K)) (h : ∀ x, r x ∈ U)
    (a : regular U) (x : X) :
    (sectionsOfRegular r U h a x ()).1 = a := rfl

theorem sectionsOfRegular_bijective [ConnectedSpace X]
    (U : Set (RZ K)) (h : ∀ x, r x ∈ U) (h' : U ⊆ range r) :
    Function.Bijective (sectionsOfRegular r U h) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  constructor
  · intro a b e
    exact Subtype.ext (congrArg (fun s : (sheaf r).Sections => (s x ()).1) e)
  · intro s
    refine ⟨⟨(s x ()).1, ?_⟩, ?_⟩
    · intro v hv
      obtain ⟨y, rfl⟩ := h' hv
      rw [section_eq r s x y]
      exact (s y ()).2
    · exact Sheets.Hom.ext (funext₂ fun y _ => Subtype.ext (section_eq r s x y))

end

/-- Inclusion of a subspace of the RZ space. -/
abbrev incl (U : Set (RZ K)) : C(U, RZ K) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev sectionsOn (U : Set (RZ K)) :
    regular U →+* (sheaf (incl U)).Sections :=
  sectionsOfRegular (incl U) U (fun x => x.2)

theorem sectionsOn_bijective (U : Set (RZ K)) [ConnectedSpace U] :
    Function.Bijective (sectionsOn U) :=
  sectionsOfRegular_bijective (incl U) U _ (fun v hv => ⟨⟨v, hv⟩, rfl⟩)

/-! ## Maps -/

section

variable {r : C(X, RZ K)} {s : C(Y, RZ L)}

/-- Any field map compatible with the valuations gives a sheaf map. -/
def sheafMap (g : C(Y, X)) (f : K →+* L)
    (h : ∀ y, (r (g y)).1 ≤ (s y).1.comap f) :
    RingSh.Map (TopSite.map g) (sheaf r) (sheaf s) where
  stalk y := valuationMap f (h y)
  good := Sheets.map_pull_iff.mpr fun y _ hv =>
    (regAt_iff s).mpr <| ((g.continuous.tendsto y).eventually ((regAt_iff r).mp hv)).mono
      fun _ hx => congrArg f hx

@[simp] theorem sheafMap_stalk (g : C(Y, X)) (f : K →+* L)
    (h : ∀ y, (r (g y)).1 ≤ (s y).1.comap f) (y : Y) :
    sheafMap g f h y = valuationMap f (h y) := rfl

theorem pullSheets_sheaf (g : C(Y, X)) (r : C(X, RZ K)) :
    (TopSite.map g).pullSheets (sheaf r).sheets = (sheaf (r.comp g)).sheets :=
  Sheets.eq_of_le (sheafMap (r := r) (s := r.comp g) g (RingHom.id K) (fun _ => le_refl _)).good

theorem pullRing_sheaf (g : C(Y, X)) (r : C(X, RZ K)) :
    (TopSite.map g).pullRing (sheaf r) = sheaf (r.comp g) :=
  (RingSh.mk.injEq ..).mpr ⟨rfl, .rfl, heq_of_eq (pullSheets_sheaf g r)⟩

end

/-- Scalars as global sections, when each valuation lies over the given scalar ring. -/
def baseSections {A : Type*} [CommRing A] (r : C(X, RZ K)) (φ : A →+* K)
    (h : ∀ x a, φ a ∈ (r x).1) : A →+* (sheaf r).Sections :=
  (sectionsOfRegular r (range r) (mem_range_self (f := r))).comp <|
    φ.codRestrict _ (by rintro a _ ⟨x, rfl⟩; exact h x a)

@[simp] theorem baseSections_val {A : Type*} [CommRing A] (r : C(X, RZ K)) (φ : A →+* K)
    (h : ∀ x a, φ a ∈ (r x).1) (a : A) (x : X) :
    (baseSections r φ h a x ()).1 = φ a := rfl

/-- Inclusion of the relative space over a valuation ring. -/
abbrev inclBase (f : K →+* L) (V : ValuationSubring K) :=
  incl (over (f '' (V : Set K)))

def base (f : K →+* L) (V : ValuationSubring K) :
    V →+* (sheaf (inclBase f V)).Sections :=
  baseSections (inclBase f V) (f.comp V.subtype) (fun x a => x.2 ⟨a, a.2, rfl⟩)

@[simp] theorem base_val (f : K →+* L) (V : ValuationSubring K) (a : V)
    (x : over (f '' (V : Set K))) :
    (base f V a x ()).1 = f a := rfl

end OAI.NumberTheory.Transcendence.RZ
