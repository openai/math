module

public import OAI.NumberTheory.Langlands.Relative.Fundamental
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Comparing extensions along the tower

Assuming compatibility of fundamental classes, we obtain proper,
surjective transition maps with the transfer compatibility.

Throughout, `Proper` relative data means the kernel (domain of the
class map) is open and the class map is proper.
-/

/-! ## Realizing relative classes -/

noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.Relative

open CFT

variable {E G A : Type} [Group E] [Group G] [CommGroup A]
  {p : E →* G} {ρ : Act G A} (R : Relative p ρ)

public structure Proper [TopologicalSpace E] [TopologicalSpace A] : Prop where
  isOpen : IsOpen (p.ker : Set E)
  isProperMap : IsProperMap R.kerHom

/-- A realizing extension for a relative class. -/
public structure Realization [TopologicalSpace A] (ρ : Act G A) (u : H2 ρ) where
  E : Type
  [group : Group E]
  [topo : TopologicalSpace E]
  [topGroup : IsTopologicalGroup E]
  [t2 : T2Space E]
  [sc : SecondCountableTopology E]
  p : E →* G
  rel : Relative p ρ
  cls : rel.cls = u
  onto : rel.Onto
  faithful : rel.Faithful
  proper : rel.Proper

attribute [instance] Realization.group Realization.topo Realization.topGroup Realization.t2
  Realization.sc

private theorem unit (z : Z2 ρ) (hz : z.val 1 1 = 1) (g) :
    z.val 1 g = 1 ∧ z.val g 1 = 1 := by
  constructor
  · have h := z.prop 1 1 g
    rw [hz, one_mul (1:G), act_one, one_mul g] at h
    exact (mul_right_cancel h).symm
  · have h := z.prop g 1 1
    rw [mul_one, hz, map_one, mul_one] at h
    exact mul_right_cancel h

private theorem exists_unit (u : H2 ρ) :
    ∃ z : Z2 ρ, H2.mk ρ z = u ∧ z.val 1 1 = 1 := by
  obtain ⟨w, rfl⟩ := H2.mk_surjective ρ u
  refine ⟨w / delta ρ (fun _ => w.val 1 1), by simp, ?_⟩
  change w.val 1 1 / (_ * ρ 1 (w.val 1 1) / _) = 1
  rw [act_one, mul_div_cancel_right, div_self']

private def Twist (z : Z2 ρ) (_hz : z.val 1 1 = 1) := G × A

variable (z : Z2 ρ) (hz : z.val 1 1 = 1)

private instance : Mul (Twist z hz) :=
  ⟨fun x y => (x.1 * y.1, x.2 * ρ x.1 y.2 * z.val x.1 y.1)⟩

private instance : One (Twist z hz) := ⟨(1, 1)⟩

private instance : Inv (Twist z hz) :=
  ⟨fun x => (x.1⁻¹, (ρ x.1⁻¹ x.2 * z.val x.1⁻¹ x.1)⁻¹)⟩

private instance : Group (Twist z hz) where
  mul_one x := by
    refine Prod.ext (mul_one x.1) ?_
    change x.2 * ρ x.1 1 * z.val x.1 1 = x.2
    rw [map_one, mul_one, (unit z hz _).2, mul_one]
  one_mul x := by
    refine Prod.ext (one_mul x.1) ?_
    change 1 * ρ 1 x.2 * z.val 1 x.1 = x.2
    rw [act_one, one_mul, (unit z hz _).1, mul_one]
  mul_assoc x y w := by
    refine Prod.ext (mul_assoc x.1 y.1 w.1) ?_
    change x.2 * ρ x.1 y.2 * z.val x.1 y.1 * ρ (x.1 * y.1) w.2 * z.val (x.1 * y.1) w.1 =
      x.2 * ρ x.1 (y.2 * ρ y.1 w.2 * z.val y.1 w.1) * z.val x.1 (y.1 * w.1)
    rw [mul_right_comm _ (z.val _ _), mul_assoc _ (z.val _ _), z.prop,
      act_mul, map_mul, map_mul]
    simp only [mul_assoc]
  inv_mul_cancel x := by
    refine Prod.ext (inv_mul_cancel x.1) ?_
    change (ρ x.1⁻¹ x.2 * z.val x.1⁻¹ x.1)⁻¹ * ρ x.1⁻¹ x.2 * z.val x.1⁻¹ x.1 = 1
    rw [mul_assoc, inv_mul_cancel]

private def proj : Twist z hz →* G where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem left (x y : Twist z hz) (hx : x.1 = 1) :
    (x * y).2 = x.2 * y.2 := by
  change x.2 * ρ x.1 y.2 * z.val x.1 y.1 = _
  rw [hx, act_one, (unit z hz _).1, mul_one]

private theorem ratio (x y : Twist z hz) (h : x.1 = y.1) :
    (x / y).2 = x.2 / y.2 := by
  have h' : proj z hz x = proj z hz y := h
  rw [eq_div_iff_mul_eq', ← left, div_mul_cancel]
  change proj z hz (x / y) = 1
  rw [map_div, h', div_self']

private def twistRel : Relative (proj z hz) ρ where
  surj g := ⟨(g, 1), rfl⟩
  ψ x := x.2
  mul hx _ := left z hz _ _ hx
  conj x y hy := by
    change (x * y / x).2 = _
    change y.1 = 1 at hy
    rw [ratio _ _ _ _ (by change x.1 * y.1 = _; rw [hy, mul_one])]
    change x.2 * ρ x.1 y.2 * z.val x.1 y.1 / x.2 = ρ x.1 y.2
    rw [hy, (unit z hz _).2, mul_one, mul_comm, mul_div_cancel_right]

private theorem cls_twist : (twistRel z hz).cls = H2.mk ρ z := by
  let s (g : G) : Twist z hz := (g, 1)
  rw [← mk_cocycle _ s (fun _ => rfl)]
  apply congrArg (H2.mk ρ)
  apply Subtype.ext
  funext g h
  erw [cocycle_val]
  change (s g * s h / s (g * h)).2 = _
  rw [ratio z hz (s g * s h) (s (g * h)) rfl]
  change 1 * ρ g 1 * z.val g h / 1 = _
  rw [map_one, one_mul, one_mul, div_one]

variable [TopologicalSpace A]

section Top

variable [TopologicalSpace G]

private instance : TopologicalSpace (Twist z hz) :=
  inferInstanceAs (TopologicalSpace (G × A))

private def kerHomeo : (proj z hz).ker ≃ₜ A where
  toFun x := x.val.2
  invFun a := ⟨(1, a), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.prop.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _

variable [DiscreteTopology G] [IsTopologicalGroup A]

private theorem twistTopGroup (h : ∀ g, Continuous (ρ g)) :
    IsTopologicalGroup (Twist z hz) := by
  have ca : Continuous (fun v : G × A => ρ v.1 v.2) :=
    continuous_prod_of_discrete_left.mpr h
  have cz : Continuous (fun v : G × G => z.val v.1 v.2) := continuous_of_discreteTopology
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · change Continuous (fun v : (G × A) × (G × A) =>
      (v.1.1 * v.2.1, v.1.2 * ρ v.1.1 v.2.2 * z.val v.1.1 v.2.1))
    exact (continuous_fst.fst.mul continuous_snd.fst).prodMk
      ((continuous_fst.snd.mul (ca.comp (continuous_fst.fst.prodMk continuous_snd.snd))).mul
        (cz.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  · change Continuous (fun v : G × A => (v.1⁻¹, (ρ v.1⁻¹ v.2 * z.val v.1⁻¹ v.1)⁻¹))
    exact continuous_fst.inv.prodMk
      (((ca.comp (continuous_fst.inv.prodMk continuous_snd)).mul
        (cz.comp (continuous_fst.inv.prodMk continuous_fst))).inv)

end Top

public theorem exists_realization [Finite G] [IsTopologicalGroup A] [T2Space A]
    [SecondCountableTopology A] (u : H2 ρ) (h : ∀ g, Continuous (ρ g)) :
    Nonempty (Realization ρ u) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨z, rfl, hz⟩ := exists_unit u
  exact ⟨{
    E := Twist z hz
    topGroup := twistTopGroup z hz h
    t2 := inferInstanceAs (T2Space (G × A))
    sc := inferInstanceAs (SecondCountableTopology (G × A))
    p := proj z hz
    rel := twistRel z hz
    cls := cls_twist z hz
    onto := fun a => ⟨(1, a), rfl, rfl⟩
    faithful := fun _ hx hx' => Prod.ext hx hx'
    proper := {
      isOpen := (isOpen_discrete ({1} : Set G)).preimage continuous_fst
      isProperMap := (kerHomeo z hz).isProperMap
    }
  }⟩

end OAI.NumberTheory.Langlands.Relative

/-! ## Transition maps -/

public section

namespace OAI.NumberTheory.Langlands.Relative

open CFT Topology

variable {E G A : Type} [Group E] [Group G] [CommGroup A]
  {p : E →* G} {ρ : Act G A} (R : Relative p ρ)

section ProperMap

variable [TopologicalSpace E] [IsTopologicalGroup E]
  {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

include R in
/-- To check properness of a hom, restrict to the open kernel of a finite quotient. -/
theorem proper_hom [Finite G] (hp : IsOpen (p.ker : Set E)) (f : E →* B)
    (hf : IsProperMap (fun x : p.ker => f x)) :
    IsProperMap f := by
  have cf : Continuous f := by
    apply continuous_of_continuousAt_one f
    exact hp.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
      (hf.continuous.continuousAt (x := 1))
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let t (w : G × p.ker) := R.sec w.1 * w.2.val
  have ct : Continuous t :=
    (continuous_of_discreteTopology.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  refine isProperMap_of_comp_of_surj ct cf ?_ ?_
  · have cs : Continuous (fun w : G × B => f (R.sec w.1)) :=
      (show Continuous (fun g => f (R.sec g)) from continuous_of_discreteTopology).comp
        continuous_fst
    let e : G × B ≃ₜ G × B :=
      ⟨⟨fun w => (w.1, f (R.sec w.1) * w.2), fun w => (w.1, (f (R.sec w.1))⁻¹ * w.2),
         fun _ => Prod.ext rfl (inv_mul_cancel_left _ _),
         fun _ => Prod.ext rfl (mul_inv_cancel_left _ _)⟩,
       continuous_fst.prodMk (cs.mul continuous_snd),
       continuous_fst.prodMk (cs.inv.mul continuous_snd)⟩
    rw [show f ∘ t = Prod.snd ∘ e ∘ Prod.map id (fun x : p.ker => f x) from
      funext fun _ => map_mul f _ _]
    exact isProperMap_snd_of_compactSpace.comp (e.isProperMap.comp (isProperMap_id.prodMap hf))
  · intro x
    refine ⟨(p x, ⟨(R.sec (p x))⁻¹ * x, ?_⟩), mul_inv_cancel_left ..⟩
    simp

end ProperMap

private theorem proper_via_embedding
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} (hg : IsEmbedding g) (h : IsProperMap (g ∘ f)) :
    IsProperMap f :=
  isProperMap_of_comp_of_inj (hg.continuous_iff.mpr h.continuous) hg.continuous h hg.injective

variable [TopologicalSpace E] [TopologicalSpace A] {R}

theorem Proper.res (h : R.Proper) (H : Subgroup G) : (R.res H).Proper where
  isOpen := by
    have e : ((sub p H).ker : Set (H.comap p)) = Subtype.val ⁻¹' (p.ker : Set E) :=
      Set.ext (sub_eq_one_iff H)
    rw [e]
    exact h.isOpen.preimage continuous_subtype_val
  isProperMap := by
    have lift (x : p.ker) : p x ∈ H := by rw [show p x = 1 from x.prop]; exact H.one_mem
    let e : (sub p H).ker ≃ₜ p.ker := {
      toFun x := ⟨x.val, (sub_eq_one_iff H _).mp x.prop⟩
      invFun x := ⟨⟨x, lift x⟩, (sub_eq_one_iff H _).mpr x.prop⟩
      left_inv _ := rfl
      right_inv _ := rfl
    }
    rw [show ⇑(R.res H).kerHom = R.kerHom ∘ e from funext fun x => res_psi R H x.val]
    exact h.isProperMap.comp e.isProperMap

/-- The group norm is proper. -/
@[expose] def ProperNorm (ρ : Act G A) : Prop :=
  ∀ [Fintype G], IsProperMap (coeffNorm ρ)

variable [Finite G] [IsTopologicalGroup E]

theorem Proper.trace [IsTopologicalGroup A] (h : R.Proper) (hn : ProperNorm ρ) :
    IsProperMap R.trace := by
  let := Fintype.ofFinite G
  apply R.proper_hom h.isOpen
  rw [show (fun x : p.ker => R.trace x) = coeffNorm ρ ∘ R.kerHom from
    funext fun x => R.trace_ker _ x.prop]
  exact IsProperMap.comp hn h.isProperMap

variable {G' A' : Type} [Group G'] [CommGroup A'] {ρ' : Act G' A'}
variable {f : G →* G'} {i : A' →* A}
  {S : Relative (f.comp p) ρ'}

theorem Lowers.proper [TopologicalSpace A'] [IsTopologicalGroup A]
    (l : R.Lowers f i S) (h : R.Proper) (hi : IsEmbedding i)
    (hn : ProperNorm (ρ.comp f.ker.subtype)) : S.Proper where
  isOpen := Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    (h.isOpen.mem_nhds p.ker.one_mem) (by
      intro x hx
      change f (p x) = 1
      rw [show p x = 1 from hx, map_one]))
  isProperMap := by
    refine proper_via_embedding hi ?_
    rw [show i ∘ S.kerHom = (R.res f.ker).trace from funext l]
    exact (h.res f.ker).trace hn

theorem into_realization {u : H2 ρ} (T : Realization ρ u)
    (h : R.Proper) (ho : R.Onto) (hc : R.cls = u) :
    ∃ φ : E →* T.E, IsProperMap φ ∧ Function.Surjective φ ∧
      (∀ x, T.p (φ x) = p x) ∧ (∀ x, p x = 1 → T.rel.ψ (φ x) = R.ψ x) := by
  obtain ⟨φ, hp, hc⟩ := R.exists_hom_of_eq T.rel T.onto T.faithful (hc.trans T.cls.symm)
  let e (x : p.ker) : T.p.ker := ⟨φ x, (hp _).trans x.prop⟩
  have inj : Function.Injective T.rel.kerHom := by
    intro x y hxy
    have hx : T.p x = 1 := x.prop
    have hy : T.p y = 1 := y.prop
    apply Subtype.ext
    rw [← div_eq_one]
    exact T.faithful _ (by rw [map_div, hx, hy, div_self'])
      (by rw [T.rel.div hx hy, div_eq_one]; exact hxy)
  refine ⟨φ, R.proper_hom h.isOpen φ ?_, ?_, hp, hc⟩
  · have ht := T.proper.isProperMap
    have he : IsClosedEmbedding T.rel.kerHom := by
      rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
      exact ⟨ht.continuous, inj, ht.isClosedMap⟩
    have epr : IsProperMap e := by
      refine proper_via_embedding he.isEmbedding ?_
      rw [show T.rel.kerHom ∘ e = R.kerHom from funext fun x => hc x x.prop]
      exact h.isProperMap
    exact (T.p.ker.isClosed_of_isOpen T.proper.isOpen).isProperMap_subtypeVal.comp epr
  · intro y
    obtain ⟨x, hx⟩ := R.surj (T.p y)
    have hy : T.p (y / φ x) = 1 := by rw [map_div, hp, hx, div_self']
    obtain ⟨z, hz, hz'⟩ := ho (T.rel.ψ (y / φ x))
    have : e ⟨z, hz⟩ = ⟨y / φ x, hy⟩ := inj ((hc z hz).trans hz')
    have hz'' : φ z = y / φ x := congrArg Subtype.val this
    exact ⟨z * x, by rw [map_mul, hz'', div_mul_cancel]⟩

variable [TopologicalSpace A'] [IsTopologicalGroup A]

/-- Transition to a lower realizing extension. -/
theorem exists_transition (hr : Fundamental ρ R.cls)
    (h : R.Proper) (ho : R.Onto)
    (d : IsInflation ρ' ρ f i) (hi : IsEmbedding i)
    (hn : ProperNorm (ρ.comp f.ker.subtype))
    {u' : H2 ρ'} (T : Realization ρ' u')
    (hc : H2.map ρ' ρ f i d.equivariant u' = R.cls ^ Nat.card f.ker) :
    ∃ φ : E →* T.E, IsProperMap φ ∧ Function.Surjective φ ∧
      (∀ x, T.p (φ x) = f (p x)) ∧
      (∀ x : f.ker.comap p, i (T.rel.ψ (φ x)) = (R.res f.ker).trace x) := by
  have := Finite.of_surjective f d.surjective
  obtain ⟨S, l⟩ := R.exists_lower _ _ d
  have hs : S.Onto := R.low_onto d l
    ((R.res f.ker).universal (hr.res R f.ker) (ho.res f.ker))
  have he : S.cls = u' := hr.injective d ((l.cls d.equivariant).trans hc.symm)
  obtain ⟨φ, hφ₁, hφ₂, hφ₃, hφ₄⟩ := into_realization T (l.proper h hi hn) hs he
  exact ⟨φ, hφ₁, hφ₂, hφ₃, fun x => by rw [hφ₄ _ x.prop, l x]⟩

end OAI.NumberTheory.Langlands.Relative
