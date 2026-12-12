module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Support
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
public import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.Betti.SubTriple
import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise

/-!
# Localization with supports

The triple sequence and excision compute the kernel of restriction to a
Zariski open U (with supports) as the image from the support on U's
complement. Cokernel vanishes when that support has no cohomology in
the next degree.
-/

@[expose] public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Transcendence.Betti

open Set

variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
  (R : Type) [Ring R] {i : ℤ}

/-- For an open immersion f, triple sequence with s = b ∪ range f. -/
lemma subTriple_open {b s : Set X} (h : b ⊆ s) (f : C(U,X))
    (hf : IsOpenEmbedding f) (hb : IsOpen b) (hs : b ∪ range f = s) :
    Function.Exact (subForget R h i) (subPull R f (mapsTo_preimage _ b) i) ∧
      (Subsingleton (subH R s (i+1)) →
        Function.Surjective (subPull R f (mapsTo_preimage _ b) i)) := by
  let g : C(U,s) := ⟨fun u => ⟨f u, hs.le (Or.inr ⟨u,rfl⟩)⟩,
    f.continuous.subtype_mk _⟩
  have hg : IsOpenEmbedding g := by
    have ho : IsOpen s := hs ▸ hb.union hf.isOpen_range
    exact IsOpenEmbedding.of_comp _ ho.isOpenEmbedding_subtypeVal hf
  have hmaps : MapsTo g (f ⁻¹' b) (subVal s ⁻¹' b) := fun _ => id
  have hbij : Function.Bijective (subPull R g hmaps i) := by
    refine subPull_bijective_interior R g hmaps rfl hg.isEmbedding (fun y => ?_) i
    rw [(hb.preimage (subVal s).continuous).interior_eq, hg.isOpen_range.interior_eq]
    rcases hs.ge y.property with hy|⟨u,hu⟩
    · exact Or.inl hy
    · exact Or.inr ⟨u, Subtype.ext hu⟩
  have w : subPull R g hmaps i ∘ₗ subPull R (subVal s) (mapsTo_preimage _ b) i =
      subPull R f (mapsTo_preimage _ b) i := subPull_comp ..
  rw [← w]
  constructor
  · intro x
    rw [LinearMap.comp_apply, map_eq_zero_iff _ hbij.injective]
    exact exact_subForget_subPull R h i x
  · intro hsub z
    obtain ⟨y,rfl⟩ := hbij.surjective z
    obtain ⟨x,rfl⟩ := (exact_subPull_subBoundary R h rfl y).mp (Subsingleton.elim ..)
    exact ⟨x,rfl⟩

end OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

open CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence.Betti

variable {S : Scheme.{0}} {U X : SFT S} (s : S.pt ℂ)
variable {Z : Closeds U.X} {W : Closeds X.X}

/-- Closed support outside the open. -/
def Hom.away (u : U ⟶ X) [IsOpenImmersion u.hom] (W : Closeds X.X) :=
  W ⊓ u.hom.opensRange.compl

lemma Hom.away_le (u : U ⟶ X) [IsOpenImmersion u.hom] : u.away W ≤ W := inf_le_left

lemma Hom.notMem_away (u : U ⟶ X) [IsOpenImmersion u.hom] (x : U.X) :
    u.hom x ∉ u.away W := fun hx => hx.2 ⟨x,rfl⟩

lemma Hom.away_lt (u : U ⟶ X) [IsOpenImmersion u.hom]
    (x : U.X) (hx : u.hom x ∈ W) : u.away W < W :=
  lt_of_le_not_ge u.away_le (fun h => u.notMem_away x (h hx))

lemma Hom.away_union (u : U ⟶ X) [IsOpenImmersion u.hom] :
    (X.anSet s W)ᶜ ∪ Set.range (u.an s) = (X.anSet s (u.away W))ᶜ := by
  rw [u.range_an]
  change _ = (X.anSet s W ∩ (X.anSet s (Set.range u.hom))ᶜ)ᶜ
  rw [Set.compl_inter, compl_compl]

lemma Hom.mapsTo_compl (f : U ⟶ X) (h : f.preclosed W ≤ Z) :
    Set.MapsTo (f.an s) (U.anSet s Z)ᶜ (X.anSet s W)ᶜ :=
  fun _ hx hy => hx (h hy)

lemma compl_anSet_mono {B : Closeds X.X} (h : W ≤ B) :
    (X.anSet s B)ᶜ ⊆ (X.anSet s W)ᶜ :=
  fun _ hx hy => hx (h hy)

variable [IsLocallyNoetherian S] {s} {R : Type} [Ring R] {i : ℤ}

lemma range_complImm_an : Set.range ((X.complImm W).an s) = (X.anSet s W)ᶜ := by
  rw [Hom.range_an, complImm, openImm_hom, Scheme.Opens.range_ι]
  rfl

/-- Comparison to cohomology relative to a subset. -/
def toSuppSub :
    X.suppH s R W i ≃ₗ[R] subH R (X.anSet s W)ᶜ i :=
  (subEquiv R _ _ ((X.complImm W).isEmbedding_an _) range_complImm_an i).symm

lemma Hom.toSuppSub_pullSupp (f : U ⟶ X) (h : f.preclosed W ≤ Z)
    (x : X.suppH s R W i) :
    toSuppSub (f.pullSupp h x) = subPull R _ (f.mapsTo_compl s h) i (toSuppSub x) := by
  rw [pullSupp_def, toSuppSub, toSuppSub, subEquiv_symm_relPullH]

lemma toSuppSub_enlargeSupp {B : Closeds X.X} (h : W ≤ B)
    (x : X.suppH s R W i) :
    toSuppSub (enlargeSupp h x) = subForget R (compl_anSet_mono s h) i (toSuppSub x) := by
  unfold enlargeSupp subForget
  erw [Hom.toSuppSub_pullSupp]
  have e (f : C(X.pt s, X.pt s)) (ef : f = .id _)
      (hf : Set.MapsTo f (X.anSet s B)ᶜ (X.anSet s W)ᶜ) :
      subPull R f hf i (toSuppSub x) =
        subPull R (.id _) (compl_anSet_mono s h) i (toSuppSub x) := by
    subst f
    rfl
  exact e _ (id_an ..) _

namespace Hom

variable (u : U ⟶ X) [IsOpenImmersion u.hom]

lemma exact_pullSupp (he : u.preclosed W = Z) :
    Function.Exact (enlargeSupp (s := s) (R := R) (i := i) (Z' := W) u.away_le)
      (u.pullSupp he.le) := by
  subst Z
  have h := subTriple_open (i := i) R (compl_anSet_mono s u.away_le) _
    (u.isOpenEmbedding_an _) (isClosed_anSet s W.isClosed).isOpen_compl (u.away_union s)
  intro x
  rw [← toSuppSub.map_eq_zero_iff, toSuppSub_pullSupp]
  refine (h.1 (toSuppSub x)).trans ?_
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := (toSuppSub (W := u.away W)).surjective y
    exact ⟨y, toSuppSub.injective ((toSuppSub_enlargeSupp _ _).trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨toSuppSub y,(toSuppSub_enlargeSupp _ _).symm⟩

lemma surjective_pullSupp (he : u.preclosed W = Z)
    (hsub : Subsingleton (X.suppH s R (u.away W) (i+1))) :
    Function.Surjective (u.pullSupp (s := s) (R := R) (i := i) he.le) := by
  subst Z
  have h := subTriple_open (i := i) R (compl_anSet_mono s u.away_le) _
    (u.isOpenEmbedding_an _) (isClosed_anSet s W.isClosed).isOpen_compl (u.away_union s)
  intro x
  obtain ⟨y,hy⟩ := h.2 (toSuppSub.symm.injective.subsingleton) (toSuppSub x)
  obtain ⟨y,rfl⟩ := (toSuppSub (W := W)).surjective y
  exact ⟨y,toSuppSub.injective ((u.toSuppSub_pullSupp _ _).trans hy)⟩

lemma injective_pullSupp (he : u.preclosed W = Z)
    (hsub : Subsingleton (X.suppH s R (u.away W) i)) :
    Function.Injective (u.pullSupp (s := s) (R := R) (i := i) he.le) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (u.exact_pullSupp he x).mp hx
  rw [hsub.allEq y 0, map_zero]

end Hom

lemma subsingleton_suppH_bot : Subsingleton (X.suppH s R ⊥ i) := by
  suffices ∀ x : X.suppH s R ⊥ i, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  apply (pullSupp_id x).symm.trans
  apply (Hom.exact_pullSupp (𝟙 X) (preclosed_id ⊥) x).mpr
  exact ⟨enlargeSupp bot_le x,(enlargeSupp_enlargeSupp ..).trans (enlargeSupp_refl _)⟩

end AlgebraicGeometry.SFT
