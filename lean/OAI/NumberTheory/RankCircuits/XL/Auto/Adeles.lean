module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Local
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hat
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeFilter

/-!
# Finite-adelic GL₂
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Compact matrices. -/
abbrev KA := ∀ q : Primes, Kq q

def integral (q : Primes) : Subgroup (Gq q) := (kin q).range

lemma isOpen_integral (q : Primes) : IsOpen (integral q : Set (Gq q)) :=
  (isOpenEmbedding_kin q).isOpen_range

abbrev Restricted :=
  RestrictedProduct Gq (fun q => integral q) cofinite

/-- Restricted product of local GL₂'s, with respect to standard maximal compact. -/
def GA := Restricted

instance : Group GA := inferInstanceAs (Group Restricted)
instance : TopologicalSpace GA := inferInstanceAs (TopologicalSpace Restricted)
instance : T2Space GA := inferInstanceAs (T2Space Restricted)

instance : IsTopologicalGroup GA := by
  have : Fact (∀ q, IsOpen (integral q : Set (Gq q))) := ⟨isOpen_integral⟩
  exact inferInstanceAs (IsTopologicalGroup Restricted)


/-- Component map. -/
def evG (q : Primes) : GA →* Gq q :=
  RestrictedProduct.evalMonoidHom (B := integral) Gq q

lemma continuous_evG (q : Primes) : Continuous (evG q) :=
  RestrictedProduct.continuous_eval _

@[ext] lemma GA.ext {x y : GA} (h : ∀ q, evG q x = evG q y) :
    x = y := RestrictedProduct.ext _ _ h

lemma GA.eventually_integral (x : GA) :
    ∀ᶠ q in cofinite, evG q x ∈ integral q :=
  x.2

def GA.of (f : ∀ q, Gq q) (h : ∀ᶠ q in cofinite, f q ∈ integral q) : GA := ⟨f,h⟩

@[simp] lemma evG_of (f : ∀ q, Gq q) (h) (q) :
    evG q (GA.of f h) = f q := rfl

/-- Embedding of compact matrices. -/
def ig : KA →* GA where
  toFun k := GA.of (fun q => kin q (k q)) (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  map_one' := GA.ext fun q => map_one (kin q)
  map_mul' x y := GA.ext fun q => map_mul (kin q) (x q) (y q)

@[simp] lemma evG_ig (q : Primes) (k : KA) : evG q (ig k) = kin q (k q) := rfl

lemma isOpenEmbedding_ig : Topology.IsOpenEmbedding ig := by
  let e : KA ≃ₜ (∀ q, integral q) :=
    Homeomorph.piCongrRight fun q => (isOpenEmbedding_kin q).isEmbedding.toHomeomorph
  exact (RestrictedProduct.isOpenEmbedding_structureMap isOpen_integral).comp
    e.isOpenEmbedding

lemma ig_injective : Function.Injective ig := isOpenEmbedding_ig.injective

lemma continuous_ig : Continuous ig := isOpenEmbedding_ig.continuous

lemma mem_range_ig (g : GA) :
    g ∈ ig.range ↔ ∀ q, evG q g ∈ integral q := by
  constructor
  · rintro ⟨k,rfl⟩ q
    exact ⟨_,rfl⟩
  · intro h
    change ∀ q, ∃ x, kin q x = _ at h
    choose k hk using h
    exact ⟨k, GA.ext hk⟩

instance : LocallyCompactSpace GA :=
  (isCompact_range continuous_ig).locallyCompactSpace_of_mem_nhds_of_group
    (isOpenEmbedding_ig.isOpen_range.mem_nhds ⟨1,map_one _⟩)

/-! ## One-place embeddings -/

namespace KA

def single (q : Primes) : Kq q →* KA where
  toFun := Pi.mulSingle q
  map_one' := Pi.mulSingle_one _
  map_mul' _ _ := Pi.mulSingle_mul ..

lemma continuous_single (q : Primes) : Continuous (single q) :=
  continuous_mulSingle _

@[simp] lemma single_self (q : Primes) (k : Kq q) : single q k q = k :=
  Pi.mulSingle_eq_same _ _

@[simp] lemma single_ne {q l : Primes} (h : l ≠ q) (k : Kq q) : single q k l = 1 :=
  Pi.mulSingle_eq_of_ne h _

end KA

/-- Embedding of the local group at q. -/
def hereG (q : Primes) : Gq q →* GA where
  toFun := RestrictedProduct.mulSingle integral q
  map_one' := RestrictedProduct.mulSingle_one _ _
  map_mul' _ _ := RestrictedProduct.mulSingle_mul ..

@[simp] lemma evG_hereG (q : Primes) (g : Gq q) : evG q (hereG q g) = g :=
  Pi.mulSingle_eq_same (M := Gq) _ _

@[simp] lemma evG_hereG_ne {q l : Primes} (h : l ≠ q) (g : Gq q) :
    evG l (hereG q g) = 1 :=
  Pi.mulSingle_eq_of_ne (M := Gq) h _

/-- Embedding of the local compact group. -/
def hereK (q : Primes) : Kq q →* GA :=
  (hereG q).comp (kin q)

@[simp] lemma hereG_kin (q : Primes) (k : Kq q) :
    hereG q (kin q k) = hereK q k := rfl

@[simp] lemma evG_hereK (q : Primes) (k : Kq q) : evG q (hereK q k) = kin q k :=
  evG_hereG ..

@[simp] lemma evG_hereK_ne {q l : Primes} (h : l ≠ q) (k : Kq q) :
    evG l (hereK q k) = 1 :=
  evG_hereG_ne h _

@[simp] lemma ig_single (q : Primes) (k : Kq q) :
    ig (KA.single q k) = hereK q k := by
  apply GA.ext
  intro l
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h]

lemma continuous_hereK (q : Primes) : Continuous (hereK q) := by
  simpa [Function.comp_def] using continuous_ig.comp (KA.continuous_single q)

lemma continuous_hereG (q : Primes) : Continuous (hereG q) := by
  apply continuous_of_continuousAt_one
  rw [← map_one (kin q), ContinuousAt, ← (isOpenEmbedding_kin q).map_nhds_eq,
    tendsto_map'_iff]
  exact (continuous_hereK q).continuousAt

lemma GA.semiconj_iff (a x y : GA) :
    SemiconjBy a x y ↔ ∀ q, SemiconjBy (evG q a) (evG q x) (evG q y) :=
  ⟨fun h q => h.map _, fun h => GA.ext (by intro q; rw [map_mul, map_mul]; exact h q)⟩

lemma semiconj_hereG (q : Primes) {a : GA} {x y : Gq q}
    (h : SemiconjBy (evG q a) x y) :
    SemiconjBy a (hereG q x) (hereG q y) := by
  rw [GA.semiconj_iff]
  intro l
  rcases eq_or_ne l q with rfl|n
  · simpa using h
  · simp [n, SemiconjBy]

lemma commute_hereG (q : Primes) {a : GA} {x : Gq q}
    (h : Commute (evG q a) x) : Commute a (hereG q x) :=
  semiconj_hereG q h

lemma conjugate_hereG (q : Primes) (a : GA) (x : Gq q) :
    a * hereG q x * a⁻¹ = hereG q (evG q a * x * (evG q a)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply semiconj_hereG
  simp [SemiconjBy]

lemma commute_hereG_ne {q l : Primes} (h : q ≠ l) (x : Gq q) (y : Gq l) :
    Commute (hereG q x) (hereG l y) := by
  apply commute_hereG
  rw [evG_hereG_ne h.symm]
  exact Commute.one_left _

end OAI.NumberTheory.RankCircuits.XL.Auto
