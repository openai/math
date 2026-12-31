module

public import OAI.NumberTheory.Langlands.AG.Grass.Pre
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.HasRankExact
public import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Incidence ideals and closed immersions of Grassmannians -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands

lemma IsBC.zero_iff_dual {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module.Projective R M] {φ : R →+* S} {f : M →ₛₗ[φ] N} (hf : IsBC f) (m : M) :
    f m = 0 ↔ ∀ g : M →ₗ[R] R, φ (g m) = 0 := by
  constructor
  · intro e g
    let p : R →ₛₗ[φ] S := ⟨⟨φ,map_add _⟩, map_mul _⟩
    rw [show φ (g m) = (p.comp g) m from rfl,
      ← hf.lift_apply, e, map_zero]
  · intro h
    obtain ⟨d, hd⟩ := Module.projective_def.mp (inferInstance : Module.Projective R M)
    rw [← hd m, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smulₛₗ, show φ (d m i) = 0 from h ((Finsupp.lapply i).comp d), zero_smul]

namespace AG
open Space

variable {k : Type} [CommRing k] {X Y : Space k}

lemma ClosedImm.of_ideal {f : X ⟶ Y} [Mono f]
    (h : ∀ ⦃A⦄ (y : Y A), ∃ I : Ideal A, ∀ ⦃B⦄ (φ : A ⟶ B),
      Y.map φ y ∈ Set.range f.app ↔ I ≤ RingHom.ker φ.hom) :
    ClosedImm f := by
  choose I hi using h
  let J : QIdeal Y := ⟨@I, by
    intro A B φ y
    refine eq_of_forall_ge_iff fun L => ?_
    obtain ⟨C, ψ, _, rfl⟩ := exists_quotient L
    rw [← hi, ← Y.map_comp, hi, Ideal.map_le_iff_le_comap]
    rfl⟩
  apply QIdeal.Defines.closedImm (I:=J)
  refine ⟨inferInstance, fun {A} y => ?_⟩
  have ker : RingHom.ker (CommAlgCat.Hom.hom (𝟙 A)) = ⊥ := RingHom.injective_iff_ker_eq_bot _ |>.mp Function.injective_id
  have e := hi y (𝟙 A)
  rw [Y.map_id, ker, le_bot_iff] at e
  exact e

namespace Grass

open QC

variable {M N : QC X} {r : ℕ} {A B : CommAlgCat.{0} k}

/-- Ideal for containment of some fixed relations in a Grass quotient. -/
lemma kernel_ideal (x : Grass M r A) (L : Submodule A (M.obj x.base)) :
    ∃ I : Ideal A, ∀ ⦃B⦄ (φ : A ⟶ B),
      spanMap (M.mapL φ (x := x.base) rfl) L ≤ ((Grass M r).map φ x).pt.kernel ↔
        I ≤ RingHom.ker φ.hom := by
  have := (hasRank_Q M r x).projective
  refine ⟨Ideal.span {a | ∃ v ∈ L, ∃ g : (Q M r).obj x →ₗ[A] A, a = g ((q M r).app x v)}, ?_⟩
  intro B φ
  erw [spanMap_le, ← ker_q, Ideal.span_le]
  have e (v : M.obj x.base) :
      v ∈ ((q M r).appL ((Grass M r).map φ x)).ker.comap (M.mapL φ rfl) ↔
        ∀ g : (Q M r).obj x →ₗ[A] A, φ.hom (g ((q M r).app x v)) = 0 := by
    exact (Iff.of_eq (congrArg (· = 0) ((q M r).naturality φ rfl v))).trans
      (((Q M r).isBC φ rfl).zero_iff_dual _)
  constructor
  · rintro h _ ⟨v,hv,g,rfl⟩
    exact (e v).mp (h hv) g
  · exact fun h v hv => (e v).mpr (fun g => h ⟨v,hv,g,rfl⟩)

namespace Build

lemma closedImm_pre {f : M ⟶ N} (r : ℕ) (hf : Surjective f) :
    ClosedImm (pre r hf) := by
  apply ClosedImm.of_ideal
  intro A x
  obtain ⟨I,h⟩ := kernel_ideal x (f.appL x.base).ker
  refine ⟨I, fun {B} φ => ?_⟩
  rw [mem_range_pre, ← h φ, IsBC.spanMap_ker (M.isBC φ rfl) (N.isBC φ rfl)
    (p' := f.appL _) (f.naturality φ rfl) (hf x.base)]
  rfl

lemma _root_.OAI.NumberTheory.Langlands.QuotientPoint.eq_of_le {R W : Type} [CommRing R] [AddCommGroup W]
    [Module R W] {x y : QuotientPoint R W r}
    (h : x.kernel ≤ y.kernel) : x = y := by
  refine QuotientPoint.ext (le_antisymm h fun v hv => ?_)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply x.hasRank.injective_of_surjective y.hasRank (Submodule.factor_surjective h)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hv

lemma diag_mem {b : X A} (x y : QuotientPoint A (M.obj b) r) :
    let z : Grass M r A := ⟨b,x⟩
    let w : Grass M r A := ⟨b,y⟩
    (∃ p, (diagonal (π M r)).app p = ⟨(z,w),rfl⟩) ↔ x.kernel ≤ y.kernel := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨e,g⟩ := Prod.mk.inj (congrArg Subtype.val hp)
    rw [show x = y from eq_of_heq (Point.mk.inj (e.symm.trans g)).2]
  · intro he
    exact ⟨⟨b,x⟩, Subtype.ext (Prod.ext rfl
      (congrArg (Point.mk _) (QuotientPoint.eq_of_le he)))⟩

lemma separated (M : QC X) (r : ℕ) : Separated (π M r) := by
  let f := diagonal (π M r)
  have : Mono f := ⟨fun _ _ e => Space.hom_ext fun _ y =>
    congrArg (·.val.1) (congrArg (·.app y) e)⟩
  refine ⟨ClosedImm.of_ideal ?_⟩
  rintro A ⟨⟨⟨b,x⟩,⟨c,y⟩⟩,e⟩
  change b = c at e
  subst c
  obtain ⟨I,h⟩ := kernel_ideal (M:=M) ⟨b,y⟩ x.kernel
  refine ⟨I, fun {B} φ => ?_⟩
  let a := x.map (M.isBC φ rfl)
  let d := y.map (M.isBC φ rfl)
  exact (diag_mem a d).trans (h φ)

end Build
end Grass
end AG
end OAI.NumberTheory.Langlands

end

/-! # Affine charts for free Grassmannians -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Grass
open _root_.CategoryTheory QC Space

variable {k : Type} [CommRing k] {X : Space k} {ι : Type} {r : ℕ}
  {A : CommAlgCat.{0} k}

namespace Chart

abbrev G (X : Space k) (ι : Type) (r : ℕ) := Grass (free X ι) r
abbrev Q' (X : Space k) (ι : Type) (r : ℕ) := Q (free X ι) r

def row (j : ι) : (Q' X ι r).Sec := Sec.map (q (free X ι) r) (freeGen _ j)

variable (X) (e : Fin r ↪ ι)

def pivot : free (G X ι r) (Fin r) ⟶ Q' X ι r := freeLift (fun t => row (e t))

lemma pivot_gen (x : G X ι r A) (t : Fin r) :
    (pivot X e).appL x (Finsupp.single t 1) = (row (e t)).eval x :=
  freeLift_app (fun t => row (e t)) x t

abbrev indices := {j : ι // j ∉ Set.range e} × Fin r
abbrev affine := AffSpace X (indices e)

open Classical in
def col (j : ι) : (free (affine X e) (Fin r)).Sec :=
  if h : j ∈ Set.range e then freeGen _ h.choose
  else
    { eval := fun z => Finsupp.equivFunOnFinite.symm (fun t => z.2 (⟨j,h⟩,t))
      naturality := by
        rintro _ _ _ _ _ rfl
        exact Finsupp.ext (fun _ => rfl) }

lemma col_on (t : Fin r) : col X e (e t) = freeGen _ t := by
  have h := Set.mem_range_self (f:=e) t
  rw [col, dite_eq_left h, e.injective h.choose_spec]

lemma col_off (z : affine X e A) (j : ι) (h : j ∉ Set.range e) (t : Fin r) :
    ((col X e j).eval z : Fin r →₀ A) t = z.2 (⟨j,h⟩,t) := by
  rw [col, dite_eq_right h]
  rfl

def matrix : free (affine X e) ι ⟶ free (affine X e) (Fin r) :=
  freeLift (col X e)

lemma surj_matrix : Surjective (matrix X e) := by
  intro A z
  rw [show Function.Surjective ((matrix X e).app z) =
    Function.Surjective ((matrix X e).appL z) from rfl, ← LinearMap.range_eq_top,
    matrix, freeLift_range]
  rw [eq_top_iff, ← (freeBasis (Fin r) z).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨t,rfl⟩
  exact ⟨e t, by beta_reduce; rw [col_on]; rfl⟩

def map : affine X e ⟶ G X ι r :=
  lift (AffSpace.π X (indices e)) (free X ι) (free_fin_hasRank _ r)
    (matrix X e) (surj_matrix X e)

@[reassoc] lemma map_π : map X e ≫ π (free X ι) r = AffSpace.π _ _ := rfl

def iso : (QC.pull (map X e)).obj (Q' X ι r) ≅ free (affine X e) (Fin r) :=
  liftIso (AffSpace.π X (indices e)) (free X ι) (free_fin_hasRank _ r)
    (matrix X e) (surj_matrix X e)

lemma inv_col (z : affine X e A) (j : ι) :
    (iso X e).inv.appL z ((col X e j).eval z) =
      (row j).eval ((map X e).app z) := by
  rw [← freeLift_app]
  exact congrArg (·.app z ((freeGen _ j).eval z))
    (liftIso_inv (AffSpace.π X (indices e)) (free X ι) (free_fin_hasRank _ r)
      (matrix X e) (surj_matrix X e))

lemma pivot_map (z : affine X e A) :
    (pivot X e).appL ((map X e).app z) = (iso X e).inv.appL z := by
  refine (freeBasis _ ((map X e).app z)).ext (fun t =>
    (pivot_gen X e _ t).trans ?_)
  have h := inv_col X e z (e t)
  rw [col_on] at h
  exact h.symm

lemma satisfies (z : affine X e A) (j : ι) {x} (hx : (map X e).app z = x) :
    (pivot X e).appL x ((col X e j).eval z) = (row j).eval x := by
  rw [← hx, pivot_map]
  exact inv_col ..

lemma inj : Function.Injective ((map X e).app : affine X e A → _) := by
  intro z w h
  refine Prod.ext (congrArg Point.base h) (funext ?_)
  rintro ⟨⟨j,hj⟩,t⟩
  have a := (satisfies X e z j h).trans (satisfies X e w j rfl).symm
  rw [pivot_map] at a
  have b : ((col X e j).eval z : Fin r →₀ A) = (col X e j).eval w :=
    ((iso X e).inv.app_bijective w).1 a
  rw [← col_off, ← col_off]
  exact DFunLike.congr_fun b _

lemma range (x : G X ι r A) :
    x ∈ Set.range (map X e).app ↔ Function.Surjective ((pivot X e).appL x) := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [pivot_map]
    exact ((iso X e).inv.app_bijective z).2
  intro h
  choose g hg using fun j => h ((row j).eval x)
  let z : affine X e A := (x.base, fun p => (g p.1 : Fin r →₀ A) p.2)
  have fac : ((pivot X e).appL x).comp ((matrix X e).appL z) =
      (q (free X ι) r).appL x := by
    apply (freeBasis _ z).ext
    intro j
    rw [LinearMap.comp_apply,
      show (matrix X e).appL z ((freeBasis _ z) j) = (col X e j).eval z
      from freeLift_app (col X e) z j]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hj
      rw [col_on]
      exact pivot_gen ..
    rw [show (col X e j).eval z = g j from
      Finsupp.ext (col_off X e z j hj)]
    exact hg _
  refine ⟨z, congrArg (Point.mk _) (QuotientPoint.eq_of_le ?_)⟩
  rw [← ker_q, ← fac]
  exact LinearMap.ker_le_ker_comp ..

lemma range_pts : Set.range (ptMap (map X e)) = surjLocus (pivot X e) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using Pt.inductionField with
    | point K z =>
      exact (surjLocus_field _ _).mpr ((range X e _).mp ⟨_, rfl⟩)
  · intro t
    induction t using Pt.inductionField with
    | point K x =>
      rw [surjLocus_field]
      intro h
      obtain ⟨z,rfl⟩ := (range X e x).mpr h
      exact ⟨point z ⊥,rfl⟩

lemma openImm : OpenImm (map X e) where
  mono := ⟨fun _ _ h => Space.hom_ext fun _ y =>
    inj X e (congrArg (·.app y) h)⟩
  isOpen := by
    rw [range_pts]
    exact (hasRank_Q ..).isBundle.isFinite.isOpen_surjLocus _
  exists_lift_point x := by
    rw [range_pts]
    exact fun h => (range X e x).mpr (((hasRank_Q ..).isBundle.isFinite.surj_iff _ x).mpr h)

lemma pick {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (h : HasRank K V r) (s : ι → V) (hs : Submodule.span K (Set.range s) = ⊤) :
    ∃ e : Fin r ↪ ι, Submodule.span K (Set.range fun t => s (e t)) = ⊤ := by
  obtain ⟨B,hB,hspan,hi⟩ := exists_linearIndependent K (Set.range s)
  replace hspan := hspan.trans hs
  have := h.finite
  have := hi.finite
  let := Fintype.ofFinite B
  let b := Module.Basis.mk hi (by simpa using hspan)
  let u := (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans h.finrank)).symm
  choose g hg using fun t => hB (u t).property
  have inj : Function.Injective g := fun t v eq => u.injective
    (Subtype.ext (by rw [← hg, eq, hg]))
  refine ⟨⟨g,inj⟩, top_unique ?_⟩
  rw [← hspan]
  apply Submodule.span_mono
  intro v hv
  obtain ⟨t, ht⟩ := u.surjective ⟨v,hv⟩
  exact ⟨t, (hg t).trans (congrArg Subtype.val ht)⟩

lemma all_span (x : G X ι r A) :
    Submodule.span A (Set.range fun j : ι => (row j).eval x) = ⊤ := by
  rw [← freeLift_range, LinearMap.range_eq_top]
  let p : free (G X ι r) ι ⟶ Q' X ι r := q (free X ι) r
  rw [show freeLift row = p from freeLift_map_gen p]
  exact surjective_q _ _ x

lemma cover (t : (G X ι r).Pt) :
    ∃ e : Fin r ↪ ι, t ∈ Set.range (ptMap (map X e)) := by
  induction t using Pt.inductionField with
  | point K x =>
    obtain ⟨e,he⟩ := pick (K:=K) (hasRank_Q _ _ x) _ (all_span X x)
    refine ⟨e,?_⟩
    rw [range_pts, surjLocus_field]
    apply LinearMap.range_eq_top (f := (pivot X e).appL x) |>.mp
    rw [pivot, freeLift_range]
    exact he

end Chart
end OAI.NumberTheory.Langlands.AG.Grass
