module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Special
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Shrinking
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Adjust
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Monic projection in root coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall Bin Envelope Function

section
variable {k : Type} [Field k] {ι : Type} {A : CommAlgCat.{0} k}

lemma here_prime (x : A ⟶ baseAlg k) :
    ptSpec A (bpt (here x)) = kernel x.hom.toRingHom :=
  PrimeSpectrum.ext (Ideal.ext (fun r => here_zero x r))

instance polyDomain : IsDomain (P k ι) :=
  inferInstanceAs (IsDomain (MvPolynomial ..))

instance polyUFD : UniqueFactorizationMonoid (P k ι) :=
  inferInstanceAs (UniqueFactorizationMonoid (MvPolynomial ..))

def marks (k : Type) [Field k] (ι : Type) : Set (PrimeSpectrum (P k (Option ι))) :=
  {kernel origin.hom.toRingHom, primeMap face ⊥}

end

variable {G : Ground} {σ ρ : Type} {D : Raw G σ ρ}

set_option backward.isDefEq.respectTransparency.types false in
structure Vessel (M : Root D) extends
    Capsule M.adjusted M.spot (marks G.k (J σ ρ)) (var none) M.v where
  d : box χ
  avoid : (project ≫ M.spot).hom d ≠ 0
  shrink : Clears j (u.hom d)
  centered : D.Centered

variable {M : Root D}

lemma vessel [Finite σ] [Finite ρ] [ChartedAPI G.k]
    {H : Geometry D} (W : M.FieldView H) : Nonempty (Vessel M) := by
  have thin : ThinAt (Spec.map M.adjusted) ((ptSpec _).symm (kernel M.spot.hom.toRingHom)) := by
    rw [← here_prime, (ptSpec _).symm_apply_apply]; exact M.thin H
  have hs : (marks G.k (J σ ρ)).Finite := (Set.finite_singleton _).insert _
  have ht : (var none : P G.k (I σ ρ)) ≠ 0 := MvPolynomial.X_ne_zero _
  have : IsIntegrallyClosed (P G.k (I σ ρ)) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨C⟩ := capsule M.adjusted M.spot (fg_map _ M.fg) _ W.dense W.adjusted_etale
    thin hs ht M.v
  obtain ⟨d, avoid, shrink⟩ := C.shrink (by rw [M.center H.centered]; exact Set.mem_insert ..)
  exact ⟨⟨C, d, avoid, shrink, H.centered⟩⟩

namespace Vessel

variable (V : Vessel M)

def θ : box V.χ ⟶ D.R := V.project ≫ M.send

def dot : box V.χ ⟶ baseAlg G.k := V.project ≫ M.spot

lemma into_θ : into V.χ ≫ V.θ = M.path := by
  rw [θ, ← Category.assoc, V.base]; rfl

lemma into_dot : into V.χ ≫ V.dot = origin := by
  rw [dot, ← Category.assoc, V.base, M.center V.centered]

lemma dot_seed : V.dot.hom (seed V.χ) = 0 := V.center

lemma site : D.site ≫ Spec.map V.θ = here V.dot := rfl

lemma inj {p q : PrimeSpectrum D.R} (eq : primeMap V.θ p = primeMap V.θ q)
    (av : V.d ∉ (primeMap V.θ p).asIdeal)
    (mem : primeMap (into V.χ) (primeMap V.θ p) ∈ marks _ _) : p = q := by
  simp only [θ, primeMap_comp] at eq av mem
  have e := V.inj_project V.shrink eq av mem
  obtain ⟨p, rfl⟩ := (ptSpec _).surjective p
  obtain ⟨q, rfl⟩ := (ptSpec _).surjective q
  rw [← ptSpec_ptMap, ← ptSpec_ptMap] at e
  exact congrArg (ptSpec _) (M.rooted.perfectEquiv.isHomeomorph.injective
    ((ptSpec _).injective e))

lemma unique_prime {p : PrimeSpectrum D.R}
    (eq : primeMap V.θ p = kernel V.dot.hom.toRingHom) :
    p = kernel D.x.toRingHom := by
  refine V.inj eq (by rw [eq]; exact V.avoid) ?_
  rw [eq]
  change kernel (into _ ≫ V.dot).hom.toRingHom ∈ _
  rw [into_dot]
  exact Set.mem_insert ..

lemma unique {p : (Spec D.R).Pt}
    (eq : ptMap (Spec.map V.θ) p = bpt (here V.dot)) :
    p = bpt D.site := by
  apply (ptSpec _).injective
  rw [show D.site = here D.spot from rfl, here_prime]
  exact V.unique_prime (by rw [← ptSpec_ptMap, eq, here_prime])

lemma ascend {T : G.Alg} [IsDomain T] [IsIntegrallyClosed T] [PerfectRing T G.p]
    (f : box V.χ ⟶ T) (unit : IsUnit (f.hom V.d))
    (ne : (into V.χ ≫ f).hom V.Δ ≠ 0) :
    ∃! y, V.θ ≫ y = f := by
  obtain ⟨g, hg, uniq⟩ := V.lift V.shrink f unit ne
  have bij : Bijective (fun y : D.R ⟶ T => M.send ≫ y) := M.rooted.perfectEquiv T
  obtain ⟨y, rfl⟩ := bij.2 g
  exact ⟨y, hg, fun z e => bij.1 (uniq _ e)⟩

end Vessel
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
