module

public import OAI.NumberTheory.Transcendence.Geo.Log.AssocSh
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Godement coaction on rings and modules

Fix a sheaf of rings `R`, with its coaction (`RingSh.coact`). The structure
of an R-module sheaf can also be encoded as a compatible coaction on the
family of stalk modules, semilinear over `R.coact`. We use this to give:

* The constructor `ModSh.ofCoact`;
* A coaction test based on generators;
* A sheaf morphism test based on generators (`ModSh.map_of_span`).

Indeed, compatibility with coaction is a semilinear condition.
This is useful for algebraic constructions such as tensor products.

Here `Geo.Log.AssocSh` is imported for the already established ring coaction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
variable {X : Site} {Y : Site}

namespace Site.G

section

variable {R : X.pt → Type*} [∀ p, Semiring (R p)]
  {A : X.pt → Type*} [∀ p, AddCommMonoid (A p)] [∀ p, Module (R p) (A p)]
  {S : X.pt → Type*} [∀ p, Semiring (S p)]
  {B : X.pt → Type*} [∀ p, AddCommMonoid (B p)] [∀ p, Module (S p) (B p)]
  {p : X.pt}

def extractLinear : G A p →ₛₗ[extractRingHom (p := p) (A := R)] A p where
  toFun := extract
  map_add' := extract_add
  map_smul' := extract_smul

def dupLinear : G A p →ₛₗ[dupRingHom (p := p) (A := R)] G (G A) p where
  toFun := dup
  map_add' := dup_add
  map_smul' := dup_smul

variable {σ : ∀ p, R p →+* S p} (u : ∀ p, A p →ₛₗ[σ p] B p)

def mapLinear : G A p →ₛₗ[mapRingHom (p := p) σ] G B p where
  __ := mapAddHom (fun p ↦ (u p).toAddMonoidHom)
  map_smul' := by
    intro r a
    change map (fun p ↦ u p) _ = map (fun p ↦ σ p) _ • map (fun p ↦ u p) _
    induction r, a using inductionOn₂
    simp [← germ_smul, LinearMap.map_smulₛₗ]

lemma mapLinear_apply (a : G A p) : mapLinear u a = map (fun p ↦ u p) a := rfl

end

variable {R : X.pt → Type*} [∀ p, CommSemiring (R p)]
  {A : X.pt → Type*} [∀ p, AddCommMonoid (A p)] [∀ p, Module (R p) (A p)]
  {B : X.pt → Type*} [∀ p, AddCommMonoid (B p)] [∀ p, Module (R p) (B p)]
  {C : X.pt → Type*} [∀ p, AddCommMonoid (C p)] [∀ p, Module (R p) (C p)]
  {p : X.pt} (u : ∀ p, A p →ₗ[R p] B p →ₗ[R p] C p)

def mapBilinear : G A p →ₗ[G R p] G B p →ₗ[G R p] G C p := by
  refine LinearMap.mk₂ _ (map₂ (fun p x y ↦ u p x y)) ?_ ?_ ?_ ?_ <;>
    intro a b c <;>
    induction a, b, c using inductionOn₃ <;>
    simp [← germ_smul, ← germ_add]

lemma mapBilinear_apply (a : G A p) (b : G B p) :
    mapBilinear u a b = map₂ (fun p x y ↦ u p x y) a b := rfl

end Site.G

namespace Geom

variable (f : Geom X Y)
  {R : X.pt → Type*} [∀ p, Semiring (R p)]
  {A : X.pt → Type*} [∀ p, AddCommMonoid (A p)] [∀ p, Module (R p) (A p)]
  {S : Y.pt → Type*} [∀ p, Semiring (S p)]
  {B : Y.pt → Type*} [∀ p, AddCommMonoid (B p)] [∀ p, Module (S p) (B p)]
  {σ : ∀ p, S (f p) →+* R p} (u : ∀ p, B (f p) →ₛₗ[σ p] A p)
  {p : X.pt}

def gOverLinear : G B (f p) →ₛₗ[f.gOverRingHom (p := p) σ] G A p where
  __ := f.gOverAddHom (fun p ↦ (u p).toAddMonoidHom)
  map_smul' := f.gOver_map₂ (fun p ↦ σ p) (fun p ↦ u p) (fun p ↦ u p)
    (fun _ ↦ (· • ·)) (fun _ ↦ (· • ·)) (fun p ↦ (u p).map_smulₛₗ)

lemma gOverLinear_apply (b : G B (f p)) :
    f.gOverLinear u b = f.gOver (fun p ↦ u p) b := rfl

end Geom

variable {R : RingSh X}

lemma RingSh.extract_coact (R : RingSh X) (p : X.pt) (r : R p) :
    (R.coact p r).extract = r := R.sheets.extract_coact p r

lemma RingSh.dup_coact (R : RingSh X) (p : X.pt) (r : R p) :
    (R.coact p r).dup = G.mapRingHom R.coact (R.coact p r) := R.sheets.dup_coact p r

namespace ModSh

def coact (M : ModSh R) (p : X.pt) : M p →ₛₗ[R.coact p] G M p where
  __ := M.sheets.coactAddHom p
  map_smul' := by
    have h : R.sheets.Map₂ M.sheets M.sheets (fun _ ↦ (· • ·)) :=
      fun _ _ _ ↦ M.good_smul
    exact h.coact p

lemma coact_apply (M : ModSh R) (p : X.pt) (x : M p) :
    M.coact p x = M.sheets.coact p x := rfl

lemma extract_coact (M : ModSh R) (p : X.pt) (x : M p) :
    (M.coact p x).extract = x := M.sheets.extract_coact p x

lemma dup_coact (M : ModSh R) (p : X.pt) (x : M p) :
    (M.coact p x).dup = G.mapLinear M.coact (M.coact p x) := M.sheets.dup_coact p x

section Constructor

variable {A : X.pt → Type*} [∀ p, AddCommGroup (A p)] [∀ p, Module (R p) (A p)]
  (δ : ∀ p, A p →ₛₗ[R.coact p] G A p)
  (h : G.IsCoaction (fun p ↦ δ p))

@[implicit_reducible] def ofCoactCore : ModSh R :=
  let a := Sheets.ofCoalgebra _ h
  have ha : a.coact = fun p x ↦ δ p x := Sheets.coact_ofCoalgebra ..
  have ha' : a.Additive :=
    Sheets.additive_of_coact_add a (by rw [ha]; exact fun p ↦ map_add (δ p))
  have hsmul : R.sheets.Map₂ a a (fun _ ↦ (· • ·)) :=
    (Sheets.map₂_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ (δ p).map_smulₛₗ)
  { stalk := A
    sheets := a
    good_zero := ha'.zero _
    good_add := fun hx ↦ ha'.add hx
    good_neg := fun hx ↦ ha'.neg hx
    good_smul := fun hx ↦ hsmul hx }

/-- Construct a module sheaf from a semilinear comonad coaction on a
family of modules. -/
abbrev ofCoact : ModSh R :=
  { ofCoactCore δ h with
    stalk := A
    instAddCommGroup := fun _ ↦ inferInstance
    instModule := fun _ ↦ inferInstance }

lemma coact_ofCoact (p : X.pt) : (ofCoact δ h).coact p = δ p :=
  LinearMap.ext fun x ↦ congrFun (congrFun (Sheets.coact_ofCoalgebra _ h) p) x

/-- The coaction axioms on a single element. -/
def CoherentAt {p : X.pt} (x : A p) : Prop :=
  (δ p x).extract = x ∧ (δ p x).dup = G.mapLinear δ (δ p x)

lemma coherentAt_of_map {B : X.pt → Type*} (b : Sheets B) (g : ∀ p, B p → A p)
    (hg : ∀ p x, δ p (g p x) = G.map g (b.coact p x)) (p : X.pt) (x : B p) :
    CoherentAt δ (g p x) :=
  ⟨by simp [hg], by
    rw [hg, G.mapLinear_apply, G.dup_map, b.dup_coact, G.map_map, G.map_map]
    simp_rw [hg]⟩

lemma coherentAt_of_map₂ {B : X.pt → Type*} {C : X.pt → Type*}
    (b : Sheets B) (c : Sheets C) (g : ∀ p, B p → C p → A p)
    (hg : ∀ p x y, δ p (g p x y) = G.map₂ g (b.coact p x) (c.coact p y))
    (p : X.pt) (x : B p) (y : C p) : CoherentAt δ (g p x y) :=
  ⟨by simp [hg], by
    rw [hg, G.mapLinear_apply, G.dup_map₂, b.dup_coact, c.dup_coact, G.map_map₂,
      G.map₂_map_left, G.map₂_map_right]
    simp_rw [hg]⟩

lemma coherentAt_zero (p : X.pt) : CoherentAt δ (0 : A p) := by simp [CoherentAt]

lemma CoherentAt.add {δ : ∀ p, A p →ₛₗ[R.coact p] G A p}
    {p : X.pt} {x y : A p} (hx : CoherentAt δ x) (hy : CoherentAt δ y) :
    CoherentAt δ (x + y) :=
  ⟨by rw [map_add, G.extract_add, hx.1, hy.1],
   by rw [map_add, G.dup_add, hx.2, hy.2, map_add]⟩

lemma CoherentAt.smul {δ : ∀ p, A p →ₛₗ[R.coact p] G A p}
    {p : X.pt} {x : A p} (r : R p) (hx : CoherentAt δ x) :
    CoherentAt δ (r • x) :=
  ⟨by rw [LinearMap.map_smulₛₗ, G.extract_smul, hx.1, R.extract_coact],
   by rw [LinearMap.map_smulₛₗ, G.dup_smul, hx.2, R.dup_coact, LinearMap.map_smulₛₗ]⟩

lemma isCoaction_of_coherentAt (hc : ∀ p (x : A p), CoherentAt δ x) :
    G.IsCoaction (fun p ↦ δ p) :=
  ⟨fun p x ↦ (hc p x).1, fun p x ↦ (hc p x).2⟩

/-- Test coaction axioms on generators. -/
lemma isCoaction_of_span (s : ∀ p, Set (A p))
    (hs : ∀ p, Submodule.span (R p) (s p) = ⊤)
    (hc : ∀ p, ∀ x ∈ s p, CoherentAt δ x) :
    G.IsCoaction (fun p ↦ δ p) := by
  apply isCoaction_of_coherentAt
  intro p x
  have : x ∈ Submodule.span (R p) (s p) := by rw [hs]; trivial
  induction this using Submodule.span_induction with
  | mem => exact hc p _ ‹_›
  | zero => exact coherentAt_zero δ p
  | add _ _ _ _ a b => exact a.add b
  | smul _ _ _ a => exact a.smul _

lemma isCoaction_of_map_span {B : X.pt → Type*} (b : Sheets B)
    (g : ∀ p, B p → A p)
    (hg : ∀ p x, δ p (g p x) = G.map g (b.coact p x))
    (hs : ∀ p, Submodule.span (R p) (Set.range (g p)) = ⊤) :
    G.IsCoaction (fun p ↦ δ p) :=
  isCoaction_of_span δ _ hs (by rintro p _ ⟨x, rfl⟩; exact coherentAt_of_map δ b g hg p x)

end Constructor

lemma Map.coact {f : Geom X Y} {S : RingSh Y} {φ : RingSh.Map f S R}
    {N : ModSh S} {M : ModSh R} (u : Map φ N M) (p : X.pt) (x : N (f p)) :
    M.coact p (u p x) = f.gOverLinear u (N.coact (f p) x) :=
  (f.map_pull_iff_coact ..).mp u.good p x

variable {S : RingSh X}
  {A : X.pt → Type*} {B : X.pt → Type*} {a : Sheets A} {b : Sheets B}

section

variable (M : ModSh R) (N : ModSh S) (σ : R.Hom S)
  (u : ∀ p, M p →ₛₗ[σ p] N p)

/-- Elements on which this candidate map respects coaction. -/
def mapDomain (p : X.pt) : Submodule (R p) (M p) where
  carrier := {x | N.coact p (u p x) = G.mapLinear u (M.coact p x)}
  zero_mem' := by simp
  add_mem' := by simp only [Set.mem_ofPred_eq]; intro _ _ hx hy; simp [hx, hy]
  smul_mem' := by
    have hσ (x : R p) : S.coact p (σ p x) = G.mapRingHom σ (R.coact p x) :=
      σ.good.coact p x
    simp only [Set.mem_ofPred_eq]
    intro r x hx
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
      LinearMap.map_smulₛₗ, hx, hσ]

lemma map_iff_mem_mapDomain :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔ ∀ p x, x ∈ M.mapDomain N σ u p :=
  Sheets.map_iff_coact ..

lemma mem_mapDomain {g : ∀ p, A p → M p}
    (hg : a.Map M.sheets g)
    (hug : a.Map N.sheets (fun p x ↦ u p (g p x))) (p : X.pt) (x : A p) :
    g p x ∈ M.mapDomain N σ u p := by
  change N.sheets.coact p _ = G.map (fun p ↦ u p) (M.sheets.coact p _)
  rw [hug.coact, hg.coact, G.map_map]

lemma mem_mapDomain₂ {g : ∀ p, A p → B p → M p}
    (hg : a.Map₂ b M.sheets g)
    (hug : a.Map₂ b N.sheets (fun p x y ↦ u p (g p x y)))
    (p : X.pt) (x : A p) (y : B p) :
    g p x y ∈ M.mapDomain N σ u p := by
  change N.sheets.coact p _ = G.map (fun p ↦ u p) (M.sheets.coact p _)
  rw [hug.coact, hg.coact, G.map_map₂]

lemma map_of_span {g : ∀ p, A p → M p}
    (hg : a.Map M.sheets g)
    (hs : ∀ p, Submodule.span (R p) (Set.range (g p)) = ⊤)
    (hug : a.Map N.sheets (fun p x ↦ u p (g p x))) :
    M.sheets.Map N.sheets (fun p ↦ u p) := by
  refine (map_iff_mem_mapDomain ..).mpr (fun p x ↦ ?_)
  suffices ⊤ ≤ M.mapDomain N σ u p from this trivial
  rw [← hs, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  exact M.mem_mapDomain N σ u hg hug p y

lemma map_of_span₂ {g : ∀ p, A p → B p → M p}
    (hg : a.Map₂ b M.sheets g)
    (hs : ∀ p, Submodule.span (R p) {z | ∃ x y, g p x y = z} = ⊤)
    (hug : a.Map₂ b N.sheets (fun p x y ↦ u p (g p x y))) :
    M.sheets.Map N.sheets (fun p ↦ u p) := by
  refine (map_iff_mem_mapDomain ..).mpr (fun p x ↦ ?_)
  suffices ⊤ ≤ M.mapDomain N σ u p from this trivial
  rw [← hs, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  exact M.mem_mapDomain₂ N σ u hg hug p x y

end

end ModSh

/-! ### Ring version of the constructor -/

namespace RingSh

variable {A : X.pt → Type*} [∀ p, CommRing (A p)]
  (δ : ∀ p, A p →+* G A p)
  (h : G.IsCoaction (fun p ↦ δ p))

@[implicit_reducible] def ofCoactCore : RingSh X :=
  let a := Sheets.ofCoalgebra _ h
  have ha : a.coact = fun p x ↦ δ p x := Sheets.coact_ofCoalgebra ..
  have ha' : a.Additive :=
    Sheets.additive_of_coact_add a (by rw [ha]; exact fun p ↦ map_add (δ p))
  have hone : a.Global 1 :=
    (Sheets.global_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ map_one (δ p))
  have hmul : a.Map₂ a a (fun _ ↦ (· * ·)) :=
    (Sheets.map₂_iff_coact ..).mpr (by rw [ha]; exact fun p ↦ map_mul (δ p))
  { stalk := A
    sheets := a
    good_zero := ha'.zero _
    good_add := fun hx ↦ ha'.add hx
    good_neg := fun hx ↦ ha'.neg hx
    good_one := hone _
    good_mul := fun hx ↦ hmul hx }

/-- Construct a sheaf of rings from a comonad coaction on a
family of rings. -/
abbrev ofCoact : RingSh X :=
  { ofCoactCore δ h with
    stalk := A
    instCommRing := fun _ ↦ inferInstance }

lemma coact_ofCoact (p : X.pt) : (ofCoact δ h).coact p = δ p :=
  RingHom.ext fun x ↦ congrFun (congrFun (Sheets.coact_ofCoalgebra _ h) p) x

end RingSh

end OAI.NumberTheory.Transcendence
