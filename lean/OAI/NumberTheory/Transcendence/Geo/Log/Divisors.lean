module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG

/-!
# Log structure from labels

`OAI.NumberTheory.Transcendence.LogSch.ofDivisors D` has as monoid the functions locally generating
monomials in the labelled ideals `D`. No hypotheses on the ideals needed for the
definitions/maps here; later mostly used with SNC divisors, then with better chart results.
In particular, unlike the full divisorial log structure, this has the intended monoid
even in families over non-normal bases.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence.LogSch

open AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{0}} {ι κ : Type*} (D : ι → X.IdealSheafData) {x : X}

/-- Submonoid of monomial ideals. -/
abbrev monomials := Submonoid.closure (Set.range D)

lemma mem_monomials (i : ι) : D i ∈ monomials D :=
  Submonoid.subset_closure (Set.mem_range_self _)

/-- Generators of monomial ideals on some neighborhood. -/
def divisorsSub (x : X) : Submonoid (X.Os x) where
  carrier := {a | ∃ I ∈ monomials D, ∃ s, X.RegAt x s ∧ s x = a ∧
    ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y}}
  one_mem' := ⟨1, one_mem _, 1, X.regAt_one _, rfl, .of_forall fun _ => by simp⟩
  mul_mem' := by
    rintro _ _ ⟨I, hI, s, hs, rfl, he⟩ ⟨J, hJ, t, ht, rfl, he'⟩
    refine ⟨I * J, mul_mem hI hJ, s * t, hs.mul ht, rfl, ?_⟩
    filter_upwards [he, he'] with _ e e'
    rw [stalk_mul, e, e', Ideal.span_singleton_mul_span_singleton]
    rfl

lemma divisorsSub_open : PrelogSh.IsOpenSub (A := X.𝒪) (divisorsSub D) := by
  refine PrelogSh.isOpenSub_of_eventually fun x s hs h => ?_
  obtain ⟨I, hI, t, ht, e, h⟩ := h
  filter_upwards [ht.eventually, ht.eventuallyEq (X.regAt_𝒪.mp hs) e, h.eventually_nhds]
    with y hy e h
  exact ⟨I, hI, t, hy, e, h⟩

lemma mem_divisorsSub_of_fg {I : X.IdealSheafData} (hI : I ∈ monomials D)
    (h : I.FG) {a : X.Os x} (e : I.stalk x = Ideal.span {a}) :
    a ∈ divisorsSub D x := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact ⟨I, hI, s, hs, rfl, (h.fgAt x).eventually_eq (fgAt_span_singleton hs) e⟩

lemma mem_divisorsSub_of_isUnit {a : X.Os x} (ha : IsUnit a) : a ∈ divisorsSub D x :=
  mem_divisorsSub_of_fg D (one_mem _) fg_top (by simp [Ideal.span_singleton_eq_top.mpr ha])

/-- Log scheme of functions generating monomials in the labelled ideals. -/
@[implicit_reducible]
def ofDivisors : LogSch where
  X := X
  log := .submonoid _ (divisorsSub_open D)
  isLog := PrelogSh.submonoid_isLog _ _
    (fun _ u => mem_divisorsSub_of_isUnit D u.isUnit)

lemma ofDivisors_injective : (ofDivisors D).log.Injective :=
  PrelogSh.submonoid_injective _ (divisorsSub_open D)

variable {D} in
lemma ofDivisors_ext {T : LogSch} {f g : ofDivisors D ⟶ T} (h : f.hom = g.hom) : f = g :=
  Hom.ext_of_inj (ofDivisors_injective D) h

lemma ofDivisors_monomial (a : (ofDivisors D).M x) :
    ∃ I ∈ monomials D, I.stalk x = Ideal.span {(ofDivisors D).α x a} := by
  obtain ⟨a, I, hI, s, -, rfl, he⟩ := a
  exact ⟨I, hI, he.self_of_nhds⟩

lemma trivialAt_ofDivisors (h : ∀ i, x ∉ (D i).support) : (ofDivisors D).TrivialAt x := by
  intro a
  obtain ⟨I, hI, e⟩ := ofDivisors_monomial D a
  rw [← Ideal.span_singleton_eq_top, ← e]
  clear e
  induction hI using Submonoid.closure_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    simpa [mem_support_iff_stalk_ne_top] using h i
  | one => simp
  | mul _ _ _ _ h₁ h₂ => simp [h₁, h₂]

/-- Log element defined by a stalk generator of a label of finite type. -/
def ofGenerator (i : ι) (h : (D i).FG)
    (a : X.Os x) (e : (D i).stalk x = Ideal.span {a}) : (ofDivisors D).M x :=
  ⟨a, mem_divisorsSub_of_fg D (mem_monomials D i) h e⟩

@[simp]
lemma α_ofGenerator (i : ι) (h : (D i).FG) (a : X.Os x) (e) :
    (ofDivisors D).α x (ofGenerator D i h a e) = a := rfl

variable {D} {E : κ → Y.IdealSheafData}

/-- Log scheme morphism, requiring the pullbacks to be globally monomial. -/
def ofDivisorsMap (f : X ⟶ Y)
    (h : ∀ i, (E i).comap f ∈ monomials D) : ofDivisors D ⟶ ofDivisors E where
  hom := f
  log := PrelogSh.Map.ofInj _ (fun x a => ⟨f.mapOs x ((ofDivisors E).α (f x) a), by
      obtain ⟨a, I, hI, s, hs, rfl, e⟩ := a
      refine ⟨I.comap f, ?_, _, hs.map f x, rfl, ?_⟩
      · clear e
        induction hI using Submonoid.closure_induction with
        | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact h i
        | one =>
          change Scheme.IdealSheafData.comap ⊤ f ∈ _
          rw [Scheme.IdealSheafData.comap_top]
          exact one_mem _
        | mul _ _ _ _ h₁ h₂ =>
          rw [comap_mul]
          exact mul_mem h₁ h₂
      · filter_upwards [(f.continuous.tendsto x).eventually e] with y ey
        rw [stalk_comap, ey, Ideal.map_span, Set.image_singleton]
        rfl⟩)
    (fun _ _ => rfl) (ofDivisors_injective D)

@[simp] lemma ofDivisorsMap_hom (f : X ⟶ Y)
    (h : ∀ i, (E i).comap f ∈ monomials D) : (ofDivisorsMap f h).hom = f := rfl

/-- In particular, a morphism matching labels. -/
def ofDivisorsMatch {E : ι → Y.IdealSheafData} (f : X ⟶ Y)
    (h : ∀ i, (E i).comap f = D i) : ofDivisors D ⟶ ofDivisors E :=
  ofDivisorsMap f fun i => by rw [h]; exact mem_monomials D i

@[simp] lemma ofDivisorsMatch_hom {E : ι → Y.IdealSheafData} (f : X ⟶ Y)
    (h : ∀ i, (E i).comap f = D i) : (ofDivisorsMatch f h).hom = f := rfl

section One

/-- Singleton version. -/
abbrev ofOne (I : X.IdealSheafData) := ofDivisors (fun _ : Unit => I)

variable {I : X.IdealSheafData} {J : Y.IdealSheafData}

lemma trivialAt_ofOne (hx : x ∉ I.support) : (ofOne I).TrivialAt x :=
  trivialAt_ofDivisors _ (fun _ => hx)

def ofOneMatch (f : X ⟶ Y) (h : J.comap f = I) : ofOne I ⟶ ofOne J :=
  ofDivisorsMatch f (fun _ => h)

@[simp] lemma ofOneMatch_hom (f : X ⟶ Y) (h : J.comap f = I) :
    (ofOneMatch f h).hom = f := rfl

def ofOneOrd (f : X ⟶ Y) (h : ∀ x, f x ∉ J.support) : units X ⟶ ofOne J :=
  fromUnits _ f fun x => trivialAt_ofOne (h x)

@[simp] lemma ofOneOrd_hom (f : X ⟶ Y) (h : ∀ x, f x ∉ J.support) :
    (ofOneOrd f h).hom = f := rfl

end One

end OAI.NumberTheory.Transcendence.LogSch
