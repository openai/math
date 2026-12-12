module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsRegular
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsGlue

/-! # Construction of the ring K model

Finish the applications of exact-category K theory that we need:

* Polynomial homotopy invariance. To see surjectivity for coherent G-theory,
  localize the projective line away from infinity. Classes supported at infinity
  can be detected via sections in sufficiently high twists, so by exactness
  restriction to the affine line is surjective. Use a short exact sequence
  (`Line.pencil`) to write restrictions as differences of pullbacks from the base.
* The Bass splitting for Laurent polynomials. Use the localization boundary on
  loops from the scalar T, computed by the skyscraper at the origin. (This gives
  the injectivity in polynomial homotopy invariance too.)

We first show these results in G-theory of noetherian rings; then transport
to K-theory for smooth rings by resolution. The resulting `RingKModel` is
obtained from our nodes on exact-category K theory, projective dimension for
smooth algebras, stable GL, and Borel.
-/

@[expose] public section
noncomputable section

open CategoryTheory Polynomial Function
open scoped LaurentPolynomial

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory
namespace ExactKModel

open Cx Glue Line

variable (M : ExactKModel) (R : Type) [CommRing R]

section

variable [IsNoetherianRing R]

theorem sky_qiso : (M.map (skyToNull R)).Qiso :=
  M.qiso_supported' (origin R) _ (null_right R)

theorem infinity_qiso : (M.map (infinityNull R)).Qiso :=
  M.qiso_cancel_last (exact_infinityNull R) (projectNull_equiv R).exact
    (M.qiso_of_equiv (projectNull_equiv R)) (M.sky_qiso R)

theorem level_null_inj (j : ℕ) (i : ℤ) :
    Injective ((M.map (ObjectProperty.ιOfLE (null_le R j))).H i) := by
  have comp : LeftInverse ((M.map ((level R j).ι ⋙ sections R j)).H i)
      (((M.map (ObjectProperty.ιOfLE (null_le R j))).H i) ∘
        ((M.map (infinityNull R)).H i)) := by
    intro x
    rw [comp_apply, ← M.H_comp (exact_infinityNull R) (.ιOfLE (null_le R j)),
      ← M.H_comp (.comp (exact_infinityNull R) (.ιOfLE (null_le R j)))
        (exact_sections R (le_refl j))]
    change (M.map (infinity R ⋙ sections R j)).H i x = _
    rw [M.map_H_iso (infinity_sections R j).some, M.H_id]
  intro x y eq
  obtain ⟨x, rfl⟩ := (M.infinity_qiso R i).2 x
  obtain ⟨y, rfl⟩ := (M.infinity_qiso R i).2 y
  exact congrArg _ (comp.injective eq)

theorem null_inj (i : ℤ) : Injective ((M.map (Null (affine R)).ι).H i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨j, h, e⟩ := M.union_zero _ (level_mono R).directed_le (level_union R)
    0 ((M.map (ObjectProperty.ιOfLE (null_le R 0))).H i x) (by
      rw [← M.H_comp (.ιOfLE (null_le R 0)) (.full_ι _)]
      exact hx)
  apply M.level_null_inj R j i
  rw [map_zero]
  rw [← M.H_comp (.ιOfLE (null_le R 0)) (.ιOfLE h)] at e
  exact e

theorem affine_surj (i : ℤ) : Surjective ((M.map (affine R)).H i) := by
  intro x
  have l := (M.localization (loc_affine R)).les
  refine (l.right rfl x).mp (M.null_inj R _ ?_)
  rw [map_zero]
  exact (l.left rfl _).mpr ⟨x, rfl⟩

theorem pencil_formula (j : ℕ) (i : ℤ) (x : (M.K (level R j).FullSubcategory).H i) :
    (M.map (affine R)).H i ((M.map (level R j).ι).H i x) =
      (M.map (poly R)).H i
        ((M.map ((level R j).ι ⋙ sections R (j+1))).H i x -
         (M.map ((level R j).ι ⋙ sections R j)).H i x) := by
  have a := exact_sections R (le_refl j)
  have b := exact_sections R (Nat.le_succ j)
  rw [map_sub, ← M.H_comp (.full_ι _) (exact_affine R),
    ← M.H_comp a (exact_poly R), ← M.H_comp b (exact_poly R)]
  have e := M.additivity (a.comp (exact_poly R)) (b.comp (exact_poly R))
    (.comp (.full_ι (level R j)) (exact_affine R))
    (Functor.whiskerLeft _ (differential R j)) (Functor.whiskerLeft _ (augment R (j+1)))
    (fun m => pencil R j _ m.property) i
  rw [e, AddMonoidHom.add_apply, add_sub_cancel_left]

theorem poly_surj (i : ℤ) : Surjective ((M.map (poly R)).H i) := by
  intro x
  obtain ⟨x, rfl⟩ := M.affine_surj R i x
  obtain ⟨j, y, rfl⟩ := M.union_surj _ (level_mono R).directed_le (level_union R) x
  exact ⟨_, (M.pencil_formula R j i y).symm⟩

end

/-! ## Bass boundary -/

open Presented

lemma laurent_fac :
    LaurentPolynomial.C = toLaurent.comp (C (R := R)) :=
  RingHom.ext fun r => (toLaurent_C r).symm

abbrev laurent : Presented R ⥤ Presented R[T;T⁻¹] :=
  baseChange LaurentPolynomial.C

lemma laurent_eq : laurent R = poly R ⋙ right R := by
  rw [laurent, laurent_fac, baseChange_comp]
  rfl

lemma exact_laurent : IsExactFn (laurent R) :=
  laurent_eq R ▸ (exact_poly R).comp (exact_right R)

lemma map_laurent :
    M.map (laurent R) = M.map (poly R) ≫ M.map (right R) := by
  rw [laurent_eq, M.map_comp (exact_poly R) (exact_right R)]

def gLoop (u : Rˣ) : (M.G R).shift 1 ⟶ M.G R :=
  M.loopMap (scalarNatIso u (𝟭 _))

def gBass : (M.G R).shift 1 ⟶ M.G R[T;T⁻¹] :=
  (M.map (laurent R)).shift 1 ≫ M.gLoop _ (laurentUnit R)

theorem gBass_eq :
    M.gBass R = M.loopMap (scalarNatIso (laurentUnit R) (poly R ⋙ right R)) := by
  rw [gBass, gLoop, ← laurent_eq, ← M.loopMap_left (exact_laurent R) .id]
  rfl

section
variable [IsNoetherianRing R]

theorem laurent_noeth : IsNoetherianRing R[T;T⁻¹] :=
  IsLocalization.isNoetherianRing (Submonoid.powers (X : R[X])) _ inferInstance

attribute [local instance] laurent_noeth

theorem gBass_boundary {i j : ℤ} (d : i+1=j) (x : ((M.G R).shift 1).H i) :
    (M.localization (loc_right R)).δ d ((M.gBass R).H i x) =
      -(M.map (skyToNull R)).H j (shift.HEquiv _ d x) := by
  rw [gBass_eq]
  obtain ⟨p, ses⟩ := ses_X R
  refine M.boundary (loc_right R) (exact_poly R)
    ((origin R).exact_pushTo (annihilated_le_null R)) (scalarNat X (poly R))
    p ses _ ?_ d x
  intro m
  change mapHom toLaurent (scalar X ((poly R).obj m)) = _
  rw [mapHom_scalar, toLaurent_X]
  rfl

theorem gBass_boundary_iso {i j : ℤ} (d : i+1=j) :
    Bijective (((M.localization (loc_right R)).δ d) ∘ ((M.gBass R).H i)) := by
  simp_rw [Function.comp_def, M.gBass_boundary]
  exact neg_bijective.comp ((M.sky_qiso R j).comp (shift.HEquiv _ d).bijective)

/-- Injectivity via the loop: multiplication by T after Laurent
extension is already seen to be injective using the boundary. -/
theorem laurent_inj (j : ℤ) : Injective ((M.map (laurent R)).H j) := by
  have d : j-1+1=j := sub_add_cancel ..
  have h := (M.gBass_boundary_iso R d).1.of_comp
  rw [gBass, comp_H, AddMonoidHom.coe_comp] at h
  intro x y e
  obtain ⟨x, rfl⟩ := (shift.HEquiv _ d).surjective x
  obtain ⟨y, rfl⟩ := (shift.HEquiv _ d).surjective y
  apply congrArg
  apply h.of_comp
  apply (shift.HEquiv _ d).injective
  rwa [Hom.HEquiv_shift, Hom.HEquiv_shift]

theorem g_polynomial : (M.map (poly R)).Qiso := by
  intro i
  have h := M.laurent_inj R i
  rw [M.map_laurent, comp_H, AddMonoidHom.coe_comp] at h
  exact ⟨h.of_comp, M.poly_surj R i⟩

theorem laurent_exact {i j : ℤ} (d : i+1=j) :
    Function.Exact ((M.map (laurent R)).H i) ((M.localization (loc_right R)).δ d) := by
  rw [map_laurent, comp_H, AddMonoidHom.coe_comp]
  intro x
  rw [(M.localization (loc_right R)).les.right d x, Set.range_comp,
    (M.poly_surj R i).range_eq, Set.image_univ]

private theorem split_sum {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {f : A →+ B} {g : B →+ C} {s : D →+ B}
    (inj : Injective f) (ex : Function.Exact f g) (iso : Bijective (g ∘ s)) :
    Bijective fun z : A × D => f z.1 + s z.2 := by
  have h (a) : g (f a) = 0 := (ex _).mpr ⟨_, rfl⟩
  constructor
  · rintro ⟨a,d⟩ ⟨b,e⟩ (eq : f a + s d = f b + s e)
    have h' := congrArg g eq
    rw [map_add, map_add, h, h, zero_add, zero_add] at h'
    obtain rfl := iso.1 h'
    rw [add_left_inj] at eq
    rw [inj eq]
  · intro b
    obtain ⟨d, hd : g (s _) = _⟩ := iso.2 (g b)
    obtain ⟨a, ha⟩ := (ex (b - s d)).mp (by rw [map_sub, hd, sub_self])
    exact ⟨(a,d), eq_sub_iff_add_eq.mp ha⟩

theorem g_bass (i : ℤ) :
    Bijective fun x : _ × _ =>
      (M.map (laurent R)).H i x.1 + (M.gBass R).H i x.2 :=
  split_sum (M.laurent_inj R i) (M.laurent_exact R rfl) (M.gBass_boundary_iso R rfl)

end

/-! ## Compare on regular rings -/

theorem k_poly (r : Regular R) (p : Regular R[X]) :
    (M.ring.map (C (R := R))).Qiso := by
  have := r.noeth
  refine (M.qiso_compare p).cancel_left ?_
  change (M.map (ProjMod.baseChange (algebraMap R R[X])) ≫ M.compare _).Qiso
  rw [M.compare_nat (exact_poly R)]
  exact (M.g_polynomial R).comp (M.qiso_compare r)

theorem compare_laurent :
    M.ring.map LaurentPolynomial.C ≫ M.compare R[T;T⁻¹] =
      M.compare R ≫ M.map (laurent R) :=
  M.compare_nat (exact_laurent R)

theorem compare_loop (u : Rˣ) :
    M.ring.loop u ≫ M.compare R =
      (M.compare R).shift 1 ≫ M.gLoop R u :=
  let h : IsExactFn (ProjMod.includeProj R) := ProjMod.isExactFn_includeProj
  (M.loopMap_right .id h (ProjMod.scalarNatIso u (𝟭 _))).symm.trans
    (M.loopMap_left h .id (scalarNatIso u (𝟭 _)))

theorem compare_bass :
    M.ring.bass R ≫ M.compare R[T;T⁻¹] =
      (M.compare R).shift 1 ≫ M.gBass R := by
  rw [RingKData.bass, gBass, Category.assoc, M.compare_loop, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (fun f => (M.gLoop _ (laurentUnit R)).comp (f.shift 1)) (M.compare_laurent R)

theorem k_bass (r : Regular R) (l : Regular R[T;T⁻¹]) (i : ℤ) :
    Bijective fun x : _ × _ =>
      (M.ring.map LaurentPolynomial.C).H i x.1 + (M.ring.bass R).H i x.2 := by
  have := r.noeth
  have s : ((M.compare R).shift 1).Qiso := (Hom.qiso_shift _).mpr (M.qiso_compare r)
  apply ((M.qiso_compare l i).of_comp_iff' _).mp
  have b := (M.g_bass R i).comp ((M.qiso_compare r i).prodMap (s i))
  apply Eq.mp _ b
  apply congrArg Bijective
  funext x
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, map_add]
  rw [← AddMonoidHom.comp_apply, ← comp_H, ← AddMonoidHom.comp_apply, ← comp_H,
    ← M.compare_laurent, ← M.compare_bass, comp_H, comp_H]
  rfl

lemma smooth_poly : (algebraMap R R[X]).Smooth :=
  RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩

lemma smooth_toLaurent : (algebraMap R[X] R[T;T⁻¹]).Smooth :=
  RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_isLocalization_Away (X : R[X]))

end ExactKModel

open ExactKModel Stable Cx

/-- Put the model together. -/
theorem HasRingKModel.assemblyStep :
    HasExactKModel → SmoothPD.{0} → StableIso → UnitsQiso → BorelBound →
    HasRingKModel := by
  rintro ⟨M⟩ pd st u b
  exact ⟨{
    toRingKData := M.ring
    tau_bijective A := M.tau_bijective st A
    tau_inj_zero := M.tau_inj_zero
    tau_lift := M.tau_lift
    loop_one := M.loop_one
    loop_nat := M.loop_nat
    eta_loop := M.eta_loop
    empty := M.empty
    nis sm _ _ h := (cone_map_iff_fiber_map ..).mpr (M.nis_k pd sm h).qiso
    gal h := M.gal h
    polynomial sm :=
      M.k_poly _ (.smooth pd sm) (.smooth pd (sm.comp (smooth_poly _)))
    bass_iso sm :=
      M.k_bass _ (.smooth pd sm)
        (.smooth pd (sm.comp ((smooth_poly _).comp (smooth_toLaurent _))))
    field_neg_one k := M.field_neg_one k st u
    field_union := M.field_union _ st
    borel k := M.borel k st b }⟩

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
