module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Plane
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.IsIntegral
/-!
# A plane model of a curve function field

* For an algebraically closed field `k`, a place through the model
  is uniquely determined by the image of the coordinate pair
  unless `X` maps to a constant. In that case, all values lie
  in the image of `k`, i.e., it descends to a place into `k`.
* Through any point of the model over any extension, there exists a place.
* Existence of a model with infinitely many split fibers
  (finite extension of the rational function field in characteristic zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

open Polynomial

/-! ### Model properties -/

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]

namespace Place

variable {p : Place K L} {q : Place L M}
variable {f : k →+* K} {g : k →+* L} {h : k →+* M}

/-- A place over `k`. -/
def Over (p : Place K L) (f : k →+* K) (g : k →+* L) := ∀ a, p.Maps (f a) (g a)

theorem Over.comp (hq : q.Over g h) (hp : p.Over f g) :
    (q.comp p).Over f h :=
  fun a => ⟨_,hp a,hq a⟩

theorem over_id (f : k →+* K) : (id K).Over f f := fun _ => rfl

theorem over_ofHom (f : k →+* K) (i : K →+* L) :
    (ofHom i).Over f (i.comp f) := fun _ => rfl

theorem Over.post (hp : p.Over f g) (i : L →+* M) :
    ((ofHom i).comp p).Over f (i.comp g) :=
  (over_ofHom _ _).comp hp

def descend (p : Place K M) (i : L →+* M) (h : ∀ x y, p.Maps x y → y ∈ Set.range i) :
    Place K L where
  graph := p.graph.comap ((RingHom.fst _ _).prod (i.comp (RingHom.snd ..)))
  functional hh hh' := i.injective (p.functional hh hh')
  complete x := by
    rcases p.complete x with (⟨y,hy⟩ | hx)
    · obtain ⟨z,rfl⟩ := h _ _ hy
      exact Or.inl ⟨z,hy⟩
    · exact Or.inr (show p.Maps _ (i 0) from (map_zero i).symm ▸ hx)

theorem descend_maps (p : Place K M) (i : L →+* M) (h) (x : K) (y : L) :
    (p.descend i h).Maps x y ↔ p.Maps x (i y) := Iff.rfl

theorem comp_descend (p : Place K M) (i : L →+* M) (h) :
    (ofHom i).comp (p.descend i h) = p := by
  apply Place.ext
  rintro x y ⟨z,hz,e⟩
  rw [← show i z = y from e]
  exact hz

end Place

namespace Plane

def evalX (f : k →+* K) (x : Pair K) := eval₂RingHom f (x 0)
def evalXY (f : k →+* K) (x : Pair K) := eval₂RingHom (evalX f x) (x 1)

structure Model (f : k →+* K) where
  F : Plane k
  x : Pair K
  ker (r : k[X][X]) : evalXY f x r = 0 ↔ F.poly ∣ r
  repr (z : K) : ∃ (r : k[X][X]) (d : k[X]),
    d ≠ 0 ∧ z = evalXY f x r / evalX f x d
  ann (z : K) : ∃ q : k[X][X], q.IsPrimitive ∧ q.eval₂ (evalX f x) z = 0
  infinite : (Set.range (fun D : F.Fiber => D.a)).Infinite

namespace Model

variable {f : k →+* K} (A : Model f)

/-- The place meets the plane model at `y`. -/
structure Meets (p : Place K L) (g : k →+* L) (y : Pair L) : Prop where
  over : p.Over f g
  maps : ∀ i, p.Maps (A.x i) (y i)

variable {p p' : Place K L} {g : k →+* L} {y : Pair L}

theorem point : A.F.eval f A.x = 0 := (A.ker _).mpr dvd_rfl

theorem meets_ofHom (i : K →+* L) :
    A.Meets (.ofHom i) (i.comp f) (i ∘ A.x) :=
  ⟨Place.over_ofHom _ _, fun _ => rfl⟩

variable {A}

theorem Meets.point (hp : A.Meets p g y) : A.F.eval g y = 0 :=
  (A.F.maps_eval hp.over hp.maps).of_zero A.point

theorem Meets.comp {q : Place L M} {h : k →+* M} {z : Pair M}
    (hp : A.Meets p g y) (hq : q.Over g h) (hm : ∀ i, q.Maps (y i) (z i)) :
    A.Meets (q.comp p) h z :=
  ⟨hq.comp hp.over, fun i => ⟨_,hp.maps i,hm i⟩⟩

theorem Meets.post (hp : A.Meets p g y) (i : L →+* M) :
    A.Meets ((Place.ofHom i).comp p) (i.comp g) (i ∘ y) :=
  hp.comp (Place.over_ofHom _ _) (fun _ => rfl)

theorem Meets.mapsX (hp : A.Meets p g y) (q : k[X]) :
    p.Maps (evalX f A.x q) (evalX g y q) :=
  Place.maps_eval₂ hp.over (hp.maps 0) _

theorem Meets.mapsXY (hp : A.Meets p g y) (q : k[X][X]) :
    p.Maps (evalXY f A.x q) (evalXY g y q) :=
  Place.maps_eval₂ hp.mapsX (hp.maps 1) _

section

variable [IsAlgClosed k]

private theorem in_range (q : k[X]) (hq : q ≠ 0) (x : L) (h : q.eval₂ g x = 0) :
    x ∈ Set.range g := by
  have hr : x ∈ (q.map g).roots := by
    rw [mem_roots (by simpa), IsRoot.def, eval_map, h]
  rw [(IsAlgClosed.splits q).roots_map, Multiset.mem_map] at hr
  obtain ⟨_,_,rfl⟩ := hr
  exact Set.mem_range_self _

theorem Meets.maps_formula (hp : A.Meets p g y) (h : y 0 ∉ Set.range g)
    (r : k[X][X]) (d : k[X]) (hd : d ≠ 0) :
    p.Maps (evalXY f A.x r / evalX f A.x d)
      (evalXY g y r / evalX g y d) := by
  have hne : evalX g y d ≠ 0 := fun e => h (in_range d hd _ e)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (hp.mapsXY _).mul ((hp.mapsX _).inv hne)

theorem Meets.unique (hp : A.Meets p g y) (hp' : A.Meets p' g y) (h : y 0 ∉ Set.range g) :
    p = p' := by
  apply Place.ext
  intro z w hw
  obtain ⟨r,d,hd,rfl⟩ := A.repr z
  rw [hw.unique (hp.maps_formula h r d hd)]
  exact hp'.maps_formula h _ _ hd

theorem Meets.in_range (hp : A.Meets p g y) (h : y 0 ∈ Set.range g)
    (z : K) (w : L) (hzw : p.Maps z w) :
    w ∈ Set.range g := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨q,hq,e⟩ := A.ann z
  let φ := evalRingHom a
  have hne : q.map φ ≠ 0 := by
    intro e'
    apply not_isUnit_X_sub_C a
    apply hq
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [dvd_iff_isRoot]
    change φ _ = 0
    rw [← coeff_map, e', coeff_zero]
  have he : evalX g y = g.comp φ := by ext; simp [evalX, φ]; simp [evalX, φ, ha]
  have hr := (Place.maps_eval₂ hp.mapsX hzw q).of_zero e
  apply Model.in_range _ hne
  rw [← eval_map, map_map, eval_map, ← he]
  exact hr

theorem Meets.factors (hp : A.Meets p g y) (h : y 0 ∈ Set.range g) :
    ∃ p₀ : Place K k, p₀.Over f (.id k) ∧ p = (Place.ofHom g).comp p₀ :=
  ⟨p.descend g (hp.in_range h), hp.over, (p.comp_descend _ _).symm⟩

end

variable (A)

theorem exists_meets_closed [IsAlgClosed L] (h : A.F.eval g y = 0) :
    ∃ p : Place K L, A.Meets p g y := by
  have ker : RingHom.ker (evalXY f A.x) ≤ RingHom.ker (evalXY g y) := by
    intro q hq
    obtain ⟨r,rfl⟩ := (A.ker q).mp hq
    rw [RingHom.mem_ker, map_mul, show evalXY g y A.F.poly = 0 from h, zero_mul]
  obtain ⟨p,hp⟩ := Place.exists_maps _ _ ker
  refine ⟨p, ?_, ?_⟩
  · intro a
    simpa [evalXY, evalX] using hp (C (C a))
  · intro i
    fin_cases i
    · simpa [evalXY, evalX] using hp (C X)
    · simpa [evalXY] using hp X

variable [IsAlgClosed k]

private theorem aux_descend (i : L →+* M) (p : Place K M)
    (hp : A.Meets p (i.comp g) (i ∘ y)) (z : K) (w : M) (hzw : p.Maps z w) :
    w ∈ Set.range i := by
  by_cases h : (i ∘ y) 0 ∈ Set.range (i.comp g)
  · obtain ⟨a,e⟩ := hp.in_range h z w hzw
    exact ⟨g a, e⟩
  obtain ⟨r,d,hd,rfl⟩ := A.repr z
  refine ⟨evalXY g y r / evalX g y d, ?_⟩
  rw [map_div₀, hzw.unique (hp.maps_formula h _ _ hd)]
  have he : evalX (i.comp g) (i ∘ y) = i.comp (evalX g y) :=
    RingHom.ext fun _ => (hom_eval₂ _ _ _ _).symm
  unfold evalXY
  rw [he]
  exact congrArg₂ (· / ·) (hom_eval₂ _ _ _ _) rfl

theorem exists_meets (h : A.F.eval g y = 0) :
    ∃ p : Place K L, A.Meets p g y := by
  let i := algebraMap L (AlgebraicClosure L)
  have e : A.F.eval (i.comp g) (i ∘ y) = 0 := by rw [← map_eval, h, map_zero]
  obtain ⟨p,hp⟩ := A.exists_meets_closed e
  exact ⟨p.descend i (A.aux_descend i p hp), hp.over, hp.maps⟩

end Model

/-! ### Many good fibers -/

private def disc (F : Plane k) :=
  F.poly.resultant (derivative F.poly) F.d (F.d-1)

private theorem sep_iff [CharZero L] (F : Plane k) (g : k[X] →+* L) :
    (F.poly.map g).Separable ↔ g F.disc ≠ 0 := by
  rw [Separable, ← isUnit_resultant_iff_isCoprime (F.monic.map g),
    natDegree_derivative, F.monic.natDegree_map, derivative_map,
    resultant_map_map, isUnit_iff_ne_zero]
  rfl

theorem mem_fiberRange [IsAlgClosed k] (F : Plane k) (a : k)
    (h : (F.poly.map (evalRingHom a)).Separable) :
    a ∈ Set.range (fun D : F.Fiber => D.a) := by
  let q := F.poly.map (evalRingHom a)
  let s : Finset k := ⟨q.roots,nodup_roots h⟩
  have hcard : s.card = F.d :=
    (IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans (F.monic.natDegree_map _)
  let e := (s.equivFinOfCardEq hcard).symm
  refine ⟨⟨a,fun i => e i, Subtype.val_injective.comp e.injective, ?_⟩,rfl⟩
  calc q
    _ = ∏ x ∈ s, (X - C x) := by
      have hs := (IsAlgClosed.splits q).eq_prod_roots
      have hm : q.Monic := F.monic.map _
      rw [hm.leadingCoeff, map_one, one_mul] at hs
      exact hs
    _ = _ := (s.prod_attach _).symm.trans (e.prod_comp (fun x => X - C (x : k))).symm

theorem infinite_fiberRange [CharZero k] [IsAlgClosed k] [CharZero L]
    (F : Plane k) (g : k[X] →+* L) (h : (F.poly.map g).Separable) :
    (Set.range (fun D : F.Fiber => D.a)).Infinite := by
  have hn : F.disc ≠ 0 := fun e => (sep_iff F g).mp h (by rw [e,map_zero])
  refine F.disc.roots.finite_toSet.infinite_compl.mono fun a ha => mem_fiberRange _ _ ?_
  exact (sep_iff _ _).mpr fun e => ha ((mem_roots hn).mpr e)

/-! ### Construction -/

open IntermediateField

section

variable {A : Type} [CommRing A] [IsDomain A]
variable [Algebra A K] [Algebra A L] [IsFractionRing A L]
variable [Algebra L K] [IsScalarTower A L K]
variable [FiniteDimensional L K] [CharZero L]

private lemma primitive : ∃ y : K, IsIntegral A y ∧ L⟮y⟯ = ⊤ := by
  have : Algebra.IsAlgebraic A K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := L)).mpr inferInstance
  obtain ⟨z,hz⟩ := Field.exists_primitive_element L K
  obtain ⟨a,ha,h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) z).exists_integral_multiple
  refine ⟨a • z,h, top_unique ?_⟩
  rw [← hz, adjoin_simple_le_iff]
  have hn : algebraMap A L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr ha
  have hm := L⟮a • z⟯.toSubalgebra.smul_mem (mem_adjoin_simple_self L (a • z)) (algebraMap A L a)⁻¹
  change z ∈ L⟮a • z⟯.toSubalgebra
  simpa only [← algebraMap_smul L a z, inv_smul_smul₀ hn] using hm

omit [CharZero L] in
private lemma denominator (y : K) (hy : L⟮y⟯ = ⊤) (z : K) :
    ∃ (r : A[X]) (a : A), a ≠ 0 ∧ z = aeval y r / algebraMap A K a := by
  have hz : z ∈ (L⟮y⟯).toSubalgebra := by rw [hy]; trivial
  rw [adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨q,rfl⟩ := hz
  obtain ⟨a,ha,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
  have hn := nonZeroDivisors.ne_zero ha
  have hne : algebraMap A K a ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A L K, Ne, map_eq_zero,
      map_eq_zero_iff _ (IsFractionRing.injective ..)]
    exact hn
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors A) q, a, hn,
    (eq_div_iff hne).mpr ?_⟩
  rw [← aeval_map_algebraMap L y, h, ← algebraMap_smul L a q, map_smul, algebraMap_smul,
    Algebra.smul_def, mul_comm]
  rfl

end

variable (k K)

private lemma primitive_ann [Algebra k[X] K] (hinj : Function.Injective (algebraMap k[X] K))
    (z : K) (hz : IsAlgebraic k[X] z) :
    ∃ q : k[X][X], q.IsPrimitive ∧ aeval z q = 0 := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid k[X]) := inferInstance
  obtain ⟨q,hn,hq⟩ := hz
  refine ⟨q.primPart, q.isPrimitive_primPart, ?_⟩
  rw [q.eq_C_content_mul_primPart, map_mul, aeval_C, mul_eq_zero,
    map_eq_zero_iff _ hinj, content_eq_zero_iff, or_iff_right hn] at hq
  exact hq

theorem model_nonempty [CharZero k] [IsAlgClosed k]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] :
    Nonempty (Model ((algebraMap (RatFunc k) K).comp (algebraMap k (RatFunc k)))) := by
  let f := (algebraMap (RatFunc k) K).comp (algebraMap k (RatFunc k))
  let := Algebra.compHom K (algebraMap k[X] (RatFunc k))
  have : IsScalarTower k[X] (RatFunc k) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have inj : Function.Injective (algebraMap k[X] K) :=
    (algebraMap (RatFunc k) K).injective.comp (IsFractionRing.injective _ _)
  have : Module.IsTorsionFree k[X] K := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have : Algebra.IsAlgebraic k[X] K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).mpr inferInstance
  obtain ⟨y,hy,ht⟩ := primitive (K := K) (L := RatFunc k) (A := k[X])
  let F : Plane k := ⟨minpoly k[X] y, minpoly.monic hy, minpoly.natDegree_pos hy⟩
  let x := ![algebraMap k[X] K X, y]
  have ex : evalX f x = algebraMap k[X] K := by
    ext
    · simp [evalX, f, IsScalarTower.algebraMap_apply k[X] (RatFunc k) K]
      rfl
    · simp [evalX, x]
  have exy : evalXY f x = (aeval (R := k[X]) y).toRingHom := by rw [evalXY, ex]; rfl
  change Nonempty (Model f)
  refine ⟨F, x, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [exy]
    exact minpoly.isIntegrallyClosed_dvd_iff hy r
  · intro z
    rw [exy, ex]
    exact denominator y ht z
  · intro z
    rw [ex]
    exact primitive_ann k K inj z (Algebra.IsAlgebraic.isAlgebraic z)
  · apply infinite_fiberRange F (algebraMap k[X] (RatFunc k))
    change ((minpoly k[X] y).map _).Separable
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions (RatFunc k) K hy]
    exact Algebra.IsSeparable.isSeparable _ _

end Plane

end OAI.NumberTheory.Transcendence.RZ
