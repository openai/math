module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.AffineChart
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Descent of geometric normal crossings

X of finite type. Given NC over an algebraic field extension K in characteristic zero,
obtain crossing charts simultaneously étale over X_K and over affine space. Encode each
(small) chart as a single finitely presented scheme over the product. Descend to a finite
subextension via approximation. Composing with the projections gives a chart
over the original field: étaleness descends along the field extension then
composes with étaleness of finite subextensions, and the boundary identification
can be checked upstairs by surjectivity.
-/

noncomputable section


namespace OAI.NumberTheory.Vojta.Geometry

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence.Spread

namespace NCDescent

variable {S T : Scheme.{0}}
variable {B Y : Scheme.{0}}

abbrev fpqc : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact

scoped instance : fpqc.IsStableUnderBaseChange := by
  let : MorphismProperty.IsStableUnderBaseChange (@Surjective ⊓ @Flat : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective) (Q := @Flat)
  exact MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective ⊓ @Flat) (Q := @QuasiCompact)

/-- Over a base S, suppose given T and B, and Y over T × B.
Data for descent to some intermediate base S', étale over S.
Namely, a model Z over S' × B. -/
structure Data (b : B ⟶ S) (s : T ⟶ S) (y : Y ⟶ T) (g : Y ⟶ B) where
  S' : Scheme.{0}
  i : S' ⟶ S
  [etale : Etale i]
  r : T ⟶ S'
  flat : fpqc r
  eq : r ≫ i = s
  Z : Scheme.{0}
  a : Y ⟶ Z
  z : Z ⟶ S'
  sq : IsPullback a y z r
  f : Z ⟶ B
  comm : f ≫ b = z ≫ i
  model : a ≫ f = g

lemma descent_tower {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (U : Tower I) [U.Good] (s : ∀ j, U.obj j ⟶ S)
    (sn : U.Natural (Tower.const I S) s)
    (se : ∀ j, j ≠ ⊤ → Etale (s j))
    (sf : ∀ j, j ≠ ⊤ → fpqc (U.map (le_top (a := j))))
    (b : B ⟶ S) [IsFP b] (y : Y ⟶ U.obj ⊤) [IsFP y]
    (g : Y ⟶ B) (e : g ≫ b = y ≫ s ⊤) :
    Nonempty (Data b (s ⊤) y g) := by
  have c := Tower.cartesian_const (I := I) b
  let P := Tower.pb c.natural sn
  let p : ∀ j, P.obj j ⟶ U.obj j := fun _ => pullback.snd _ _
  let q : ∀ j, P.obj j ⟶ B := fun _ => pullback.fst _ _
  have cp : P.Cartesian U p := c.pb_snd sn
  have fp (j) : IsFP (p j) := inferInstanceAs (IsFP (pullback.snd b (s j)))
  have := cp.good fp
  let l : Y ⟶ P.obj ⊤ := pullback.lift g y e
  have ls : l ≫ p ⊤ = y := pullback.lift_snd ..
  have : IsFP (l ≫ p ⊤) := ls.symm ▸ ‹IsFP y›
  have := IsFP.of_comp l (p ⊤)
  have := Approximation.assemblyStep.{0}
  obtain ⟨j, hj, Z, v, a, -, sq⟩ := (Approximation.descends P l).exists_stage
  have et := se j hj
  have pq : P.map le_top ≫ q j = q ⊤ :=
    (Tower.natural_pb_fst c.natural sn le_top).trans (Category.comp_id _)
  refine ⟨{
    S' := U.obj j
    i := s j
    r := U.map le_top
    flat := sf j hj
    eq := (sn le_top).trans (Category.comp_id _)
    Z := Z
    a := a
    z := v ≫ p j
    sq := ls ▸ sq.paste_vert (cp le_top)
    f := v ≫ q j
    comm := ?_
    model := ?_
  }⟩
  · rw [Category.assoc, Category.assoc]
    exact congrArg (v ≫ ·) pullback.condition
  · rw [sq.w_assoc, pq]
    exact pullback.lift_fst ..

variable {k K : Type} [Field k] [Field K]

lemma field_fpqc (f : Sp K ⟶ Sp k) : fpqc f :=
  ⟨⟨⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩, inferInstance⟩,
    inferInstance⟩

variable [Algebra k K] [CharZero k] [Algebra.IsAlgebraic k K]

lemma descent (b : B ⟶ Sp k) [IsFP b] (y : Y ⟶ Sp K) [IsFP y]
    (g : Y ⟶ B) (e : g ≫ b = y ≫ Sp.map (algebraMap k K)) :
    Nonempty (Data b (Sp.map (algebraMap k K)) y g) := by
  classical
  let U := (RingTower.alg k K).spec
  let F (i : Finset K) := IntermediateField.adjoin k (i : Set K)
  let s : ∀ i, U.obj i ⟶ Sp k :=
    WithTop.recTopCoe (Sp.map (algebraMap k K)) (fun i => Sp.map (algebraMap k (F i)))
  have : @IsFP _ (U.obj ⊤) y := ‹IsFP y›
  refine descent_tower U s ?_ ?_ ?_ b y g e
  · intro i j h
    change U.map h ≫ s i = s j ≫ 𝟙 _
    rw [Category.comp_id]
    cases i with
    | top =>
      obtain rfl := top_unique h
      rw [U.map_refl, Category.id_comp]
    | coe i =>
      cases j with
      | top => exact (Sp.map_comp (F i).val.toRingHom _).symm
      | coe j =>
        have hij : F i ≤ F j := IntermediateField.adjoin.mono k _ _
          (show i ≤ j from WithTop.coe_le_coe.mp h)
        exact (Sp.map_comp (IntermediateField.inclusion hij).toRingHom (algebraMap k (F i))).symm
  · intro i hi
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    change Etale (Sp.map (algebraMap k (F i)))
    have := RingTower.finite_alg k K i
    have h : Algebra.Etale k (F i) := .mk (Algebra.FormallyEtale.of_isSeparable k (F i))
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr h)
  · intro i hi
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    exact field_fpqc (k := F i) (K := K) _

variable {X XK : Scheme.{0}}

lemma Data.etale_map {b : B ⟶ S} {s : T ⟶ S} {y : Y ⟶ T} {g : Y ⟶ B}
    (d : Data b s y g)
    {q : XK ⟶ X} {x : X ⟶ S} {xK : XK ⟶ T}
    (sq : IsPullback q xK x s) (h : Y ⟶ XK) [Etale h] (hy : h ≫ xK = y)
    (u : d.Z ⟶ X) (hu : d.a ≫ u = h ≫ q) (ux : u ≫ x = d.z ≫ d.i) :
    Etale u := by
  let t := pullback.lift u d.z ux
  let v := pullback.lift q (xK ≫ d.r) (show q ≫ x = _ by rw [sq.w, Category.assoc, d.eq])
  have vsq : IsPullback v xK (pullback.snd x d.i) d.r := by
    refine IsPullback.of_right ?_ (pullback.lift_snd ..) (.of_hasPullback x d.i)
    rw [show v ≫ pullback.fst x d.i = q from pullback.lift_fst .., d.eq]
    exact sq
  have ts : t ≫ pullback.snd _ _ = d.z := pullback.lift_snd ..
  have tf : t ≫ pullback.fst _ _ = u := pullback.lift_fst ..
  have tq : IsPullback d.a h t v := by
    refine IsPullback.of_bot ?_ ?_ vsq
    · rw [hy, ts]; exact d.sq
    · apply pullback.hom_ext
      · have vf : v ≫ pullback.fst _ _ = q := pullback.lift_fst ..
        rw [Category.assoc, tf, hu, Category.assoc, vf]
      · rw [Category.assoc, ts, Category.assoc, vsq.w, ← Category.assoc, hy, d.sq.w]
  have hv : fpqc v := MorphismProperty.of_isPullback vsq.flip d.flat
  have : Etale t := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Etale) tq.flip hv ‹Etale h›
  have := d.etale
  rw [← tf]; infer_instance

lemma local_descent
    {π : X ⟶ Sp k} [IsFP π] {q : XK ⟶ X} {πK : XK ⟶ Sp K}
    (sq : IsPullback q πK π (Sp.map (algebraMap k K)))
    (D : Set X) (h : Y ⟶ XK) [Etale h] [IsAffine Y]
    {ι : Type} (a : Y ⟶ 𝔸(ι; Sp K)) (J : Set ι)
    (c : CrossingChart (h ≫ πK) (h ⁻¹' (q ⁻¹' D)) a J) (y : Y) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ X), Etale p ∧ q (h y) ∈ Set.range p ∧
      SNC (p ≫ π) (p ⁻¹' D) := by
  have := c.finite
  have := c.etale
  let P := 𝔸(ι; Sp k) ↘ Sp k
  let s := Sp.map (algebraMap k K)
  let A := AffineSpace.map ι s
  have comm : (h ≫ q) ≫ π = (a ≫ A) ≫ P := by
    have e : A ≫ P = _ := AffineSpace.map_over s
    rw [Category.assoc, sq.w, Category.assoc, e, ← Category.assoc a, c.over, Category.assoc]
  have : IsFP P := ⟨⟩
  have : IsFP (h ≫ πK) := by rw [← c.over]; exact ⟨⟩
  obtain ⟨d⟩ := descent (pullback.fst π P ≫ π) (h ≫ πK) (pullback.lift _ _ comm)
    (by rw [pullback.lift_fst_assoc, Category.assoc, sq.w, Category.assoc])
  let p := d.f ≫ pullback.fst _ _
  let v := d.f ≫ pullback.snd _ _
  have hp : p ≫ π = d.z ≫ d.i := (Category.assoc ..).trans d.comm
  have hv : v ≫ P = d.z ≫ d.i := by
    unfold v; rw [Category.assoc, ← pullback.condition, d.comm]
  have pp : d.a ≫ p = h ≫ q := by
    dsimp [p]; rw [← Category.assoc, d.model, pullback.lift_fst]
  have vv : d.a ≫ v = a ≫ A := by
    dsimp [v]; rw [← Category.assoc, d.model, pullback.lift_snd]
  refine ⟨_, p, d.etale_map sq h rfl p pp hp,
    ⟨d.a y, congrArg (fun f => f y) pp⟩, ?_⟩
  apply CrossingChart.snc (a := v) (J := J)
  refine ⟨c.finite,
    d.etale_map (AffineSpace.isPullback_map _) a c.over v vv hv, hv.trans hp.symm, ?_⟩
  have fa : fpqc d.a := MorphismProperty.of_isPullback d.sq.flip d.flat
  intro z
  obtain ⟨t, rfl⟩ := fa.1.1.1 z
  have vvt : v (d.a t) = A (a t) := congrArg (fun f => f t) vv
  change (d.a ≫ p) t ∈ D ↔ _
  rw [pp, vvt]
  refine (c.mem_iff t).trans (exists_congr fun i => and_congr_right fun _ => not_congr ?_)
  rw [← AffineSpace.map_appTop_coord s i, ← Scheme.Hom.preimage_basicOpen_top]
  rfl

end NCDescent

open NCDescent

public theorem nc_iff_baseChange
    {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k]
    [Algebra.IsAlgebraic k K] {X XK : Scheme.{0}} {π : X ⟶ Sp k}
    [QuasiCompact π] [LocallyOfFiniteType π] {q : XK ⟶ X} {πK : XK ⟶ Sp K}
    (sq : IsPullback q πK π (Sp.map (algebraMap k K))) (D : Set X) :
    NC π D ↔ NC πK (q ⁻¹' D) := by
  refine ⟨NC.baseChange sq, fun h x => ?_⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsFP π := ⟨⟩
  have fq : fpqc q := MorphismProperty.of_isPullback sq.flip (field_fpqc _)
  obtain ⟨t, rfl⟩ := fq.1.1.1 x
  obtain ⟨Y, p, _, ⟨y, rfl⟩, ι, a, J, c⟩ := nc_iff_etaleLocallyCrossing.mp h t
  obtain ⟨U, aff, hy, -⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  have : IsAffine U.toScheme := aff
  exact local_descent sq D (U.ι ≫ p) (U.ι ≫ a) J
    (by rw [Category.assoc]; exact c.precomp _) ⟨y, hy⟩

end OAI.NumberTheory.Vojta.Geometry
