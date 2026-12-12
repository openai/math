module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.LocallyContractible
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
import OAI.Topology.UniversalCover
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Regular covers and deck groups

Support lemmas for finite-monodromy fields, e.g. *Arithmetic estimates* §C.

* `Reg` basics: quotient covering, deck/fiber; `Reg.universal` (from
  IteratedPeriods), `Reg.pi`.
* Towers of regular covers (`Reg.between`, `Reg.descend`).
* `Reg.intermediate`: quotient of the total space by a normal subgroup
  yields a regular covering.
  `DeckQuotients.small`: factor through a finite-sheeted cover
  subordinate to any finite-index subgroup.
* Further facts including second countability of the total space of
  a path-connected cover of a second countable space.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Filter _root_.Topology

variable {U S T : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T]
  {p : U → S} {b : T → S} {q : U → T}

namespace Reg

lemma deck_ext (hp : Reg p) {γ δ : deck p} {x : U} (h : γ.val x = δ.val x) : γ = δ := by
  have := hp.connected
  apply Subtype.ext
  have eqn : p ∘ γ.val = p ∘ δ.val :=
    funext fun y => (deck_act γ y).trans (deck_act δ y).symm
  exact DFunLike.coe_injective (hp.cover.eq_of_comp_eq γ.val.continuous δ.val.continuous eqn x h)

/- Local instances: allow writing the tautological action multiplicatively,
to use the API of `IsQuotientCoveringMap`. -/
local instance : MulAction (U ≃ₜ U) U where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance (D : Subgroup (U ≃ₜ U)) : ContinuousConstSMul D U :=
  ⟨fun γ => γ.val.continuous⟩

lemma quotient (hp : Reg p) : IsQuotientCoveringMap p (deck p) := by
  rw [isQuotientCoveringMap_iff_isCoveringMap_and]
  refine ⟨hp.cover, hp.surj, inferInstance, ⟨fun _ _ _ => hp.deck_ext⟩, ?_⟩
  intro x y
  exact ⟨fun h => hp.transitive h.symm, fun ⟨γ, e⟩ => (congrArg p e.symm).trans (deck_act γ y)⟩

lemma ncard (hp : Reg p) (x : S) : (p ⁻¹' {x}).ncard = Nat.card (deck p) := by
  obtain ⟨u, rfl⟩ := hp.surj x
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (hp.quotient.fiberEquivGroup ⟨u, rfl⟩)

lemma finite (hp : Reg p) (fin : ∀ x, (p ⁻¹' {x}).Finite) : Finite (deck p) := by
  have := hp.connected
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  have := (fin (p u)).to_subtype
  exact Finite.of_equiv _ (hp.quotient.fiberEquivGroup (x := p u) ⟨u, rfl⟩)

lemma pi [SimplyConnectedSpace U] (hp : Reg p) (u : U) :
    ∃ e : FundamentalGroup S (p u) ≃* (deck p)ᵐᵒᵖ,
      ∀ γ, (e γ).unop.val u = (hp.cover.monodromy γ ⟨u, rfl⟩).val :=
  ⟨hp.quotient.fundamentalGroupEquiv ⟨u, rfl⟩,
    fun _ => hp.quotient.unop_fundamentalGroupToMulOpposite_smul⟩

lemma of_simply [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (hp : IsCoveringMap p) (sp : Function.Surjective p) : Reg p := by
  refine ⟨inferInstance, sp, hp, ?_⟩
  intro x y h
  obtain ⟨g, ⟨gx, pg⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x y h.symm
  obtain ⟨k, ⟨ky, pk⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ y x h
  -- Mutual lifts, as in OAI.NumberTheory.Transcendence.PeriodSystems.MarkedBase.Rectangle (mutualLift, in turn
  -- from Crown.homeo); keep dependencies small.
  have inv (a b : C(U, U)) (pa : p ∘ a = p) (pb : p ∘ b = p) (u v : U)
      (au : a u = v) (bv : b v = u) : Function.LeftInverse b a :=
    congrFun (hp.eq_of_comp_eq (b.continuous.comp a.continuous) continuous_id
      (funext fun t => (congrFun pb _).trans (congrFun pa t)) u ((congrArg b au).trans bv))
  let e : U ≃ₜ U := ⟨⟨g, k, inv g k pg pk x y gx ky, inv k g pk pg y x ky gx⟩,
    g.continuous, k.continuous⟩
  exact ⟨⟨e, congrFun pg⟩, gx⟩

lemma universal (S : Type) [TopologicalSpace S] [StronglyLocallyContractibleSpace S]
    [ConnectedSpace S] :
    ∃ (U : Type) (_ : TopologicalSpace U) (p : U → S), SimplyConnectedSpace U ∧ Reg p := by
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨e⟩ := OAI.Topology.exists_universalCover s
  have := Curves.Covering.locallyPath e.covering
  exact ⟨_, _, _, inferInstance, of_simply e.covering e.surjective⟩

/-- Criterion by a group of deck transformations. -/
private lemma criterion [ConnectedSpace U]
    (o : IsOpenQuotientMap p) (j : IsLocallyInjective p)
    (D : Subgroup (U ≃ₜ U)) (sub : D ≤ deck p)
    (free : ∀ (γ : D) (x : U), γ.val x = x → γ = 1)
    (move : ∀ x y : U, p x = p y → ∃ γ : D, γ.val x = y) : Reg p := by
  have q : IsQuotientCoveringMap p D := by
    refine ⟨o.isQuotientMap, inferInstance, ?_, ?_⟩
    · exact fun {x y} => ⟨fun e => move y x e.symm,
        fun ⟨γ, h⟩ => (congrArg p h.symm).trans (sub γ.property y)⟩
    intro x
    obtain ⟨V, hV, i⟩ := j x
    refine ⟨V, hV.mem_nhds i.1, ?_⟩
    rintro γ ⟨_, ⟨y, hy, rfl⟩, z⟩
    exact free γ y (i.2 z hy (sub γ.property y))
  refine ⟨inferInstance, o.surjective, q.isCoveringMap, ?_⟩
  intro x y h
  obtain ⟨γ, e⟩ := move x y h
  exact ⟨⟨_, sub γ.property⟩, e⟩

-- Compare `IsLocalHomeomorph.isCoveringMap_of_deck` (Geo.Betti.SmoothCover);
-- here we give up Hausdorff and use Mathlib's quotient theory with freeness.
private lemma reg_of_factor (hp : Reg p) (o : IsOpenQuotientMap q) (eqn : b ∘ q = p)
    (move : ∀ x y, q x = q y → ∃ γ : deck q, γ.val x = y) : Reg q := by
  subst p
  have := hp.connected
  refine criterion o ?_ (deck q) le_rfl ?_ move
  · intro x
    obtain ⟨V, openV, hx, i⟩ := hp.cover.isLocalHomeomorph.isLocallyInjective x
    exact ⟨V, openV, hx, fun _ ha _ hb e => i ha hb (congrArg b e)⟩
  intro γ x e
  let g : deck (b ∘ q) := ⟨γ.val, fun y => congrArg b (deck_act γ y)⟩
  have : g = 1 := hp.deck_ext (x := x) e
  exact Subtype.ext ((Subtype.ext_iff.mp this : g.val = _))

/-- In a tower of coverings with the composite regular, the first
factor (only assumed continuous) is itself a regular covering. -/
lemma between [PathConnectedSpace T]
    (hp : Reg p) (hb : IsCoveringMap b) (hq : Continuous q) (e : b ∘ q = p) : Reg q := by
  subst p
  have := hp.connected
  have lh := hp.cover.isLocalHomeomorph.of_comp hb.isLocalHomeomorph hq
  refine reg_of_factor hp ⟨?_, hq, lh.isOpenMap⟩ rfl ?_
  · intro y
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    let γ := PathConnectedSpace.somePath (q u) y
    let h : C(unitInterval, S) := ⟨_, hb.continuous.comp γ.continuous⟩
    have hz : h 0 = _ := congrArg b γ.source
    let g := hp.cover.liftPath h u hz
    have eqn : q ∘ g = γ :=
      hb.eq_of_comp_eq (hq.comp g.continuous) γ.continuous (hp.cover.liftPath_lifts _ _ hz) 0
        ((congrArg q (hp.cover.liftPath_zero _ _ hz)).trans γ.source.symm)
    exact ⟨_, (congrFun eqn 1).trans γ.target⟩
  intro x y h
  obtain ⟨γ, e⟩ := hp.transitive (x := x) (y := y) (congrArg b h)
  have : q ∘ γ.val = q :=
    hb.eq_of_comp_eq (hq.comp γ.val.continuous) hq (funext (deck_act γ)) x
      ((congrArg q e).trans h.symm)
  exact ⟨⟨γ.val, congrFun this⟩, e⟩

lemma descend (hp : Reg p) (hb : Reg b) (hq : Continuous q) (sq : Function.Surjective q)
    (e : b ∘ q = p) :
    ∃ ψ : deck p →* deck b,
      (∀ (γ : deck p) x, q (γ.val x) = (ψ γ).val (q x)) ∧ Function.Surjective ψ := by
  subst p
  have := hp.connected
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  have step (γ : deck (b ∘ q)) : ∃ δ : deck b, ∀ y, q (γ.val y) = δ.val (q y) := by
    obtain ⟨δ, e⟩ := hb.transitive (x := q x) (y := q (γ.val x)) (deck_act γ x).symm
    exact ⟨δ, congrFun (hb.cover.eq_of_comp_eq (hq.comp γ.val.continuous)
      (δ.val.continuous.comp hq)
      (funext fun y => (deck_act γ y).trans (deck_act δ _).symm) x e.symm)⟩
  choose f h using step
  refine ⟨⟨⟨f, hb.deck_ext (x := q x) (h 1 x).symm⟩, ?_⟩, h, ?_⟩
  · intro γ δ
    apply hb.deck_ext (x := q x)
    change (f _).val _ = (f γ).val ((f δ).val _)
    rw [← h, ← h, ← h]
    rfl
  intro δ
  obtain ⟨y, e⟩ := sq (δ.val (q x))
  obtain ⟨γ, rfl⟩ := hp.transitive (x := x) (y := y) ((congrArg b e).trans (deck_act δ _)).symm
  exact ⟨γ, hb.deck_ext ((h _ _).symm.trans e)⟩

lemma desc_map {Z : Type*} [TopologicalSpace Z] {f : U → Z} (hq : IsOpenQuotientMap q)
    (hf : Continuous f) (h : Function.FactorsThrough f q) :
    ∃ g : T → Z, Continuous g ∧ ∀ x, g (q x) = f x := by
  let a : C(U, T) := ⟨q, hq.continuous⟩
  have ha : IsQuotientMap a := hq.isQuotientMap
  let c : C(U, Z) := ⟨f, hf⟩
  exact ⟨_, (ha.lift c h).continuous, DFunLike.congr_fun (ha.lift_comp c h)⟩

/-- If the fibers of the intermediate cover are the orbits of a
normal subgroup, then the bottom covering is regular. Use the group
of transformations induced from deck transformations upstairs. -/
private lemma reg_base (hp : Reg p) (N : Subgroup (deck p)) [hN : N.Normal]
    (hq : Reg q) (e : b ∘ q = p)
    (orb : ∀ x y, q x = q y ↔ ∃ γ ∈ N, γ.val x = y) : Reg b := by
  subst p
  have o := hq.quotient.isOpenQuotientMap
  let D : Subgroup (T ≃ₜ T) := {
    carrier := {g | ∃ γ : deck (b ∘ q), ∀ x, g (q x) = q (γ.val x)}
    one_mem' := ⟨1, fun _ => rfl⟩
    mul_mem' := by
      rintro g k ⟨γ, r⟩ ⟨δ, s⟩
      exact ⟨γ * δ, fun x => (congrArg g (s x)).trans (r _)⟩
    inv_mem' := by
      rintro g ⟨γ, r⟩
      refine ⟨γ⁻¹, fun x => g.injective ?_⟩
      change g (g.symm _) = g (q (γ.val.symm _))
      rw [r, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] }
  have lb : IsLocalHomeomorph b := by
    have h := hp.cover.isLocalHomeomorph
    have k := hq.cover.isLocalHomeomorph
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h k ⊢
    simpa only [image_univ, hq.surj.range_eq] using h.of_comp_right k
  have := hp.connected
  have := hq.surj.connectedSpace hq.cover.continuous
  refine criterion ⟨hp.surj.of_comp, lb.continuous, lb.isOpenMap⟩ lb.isLocallyInjective D ?_ ?_ ?_
  · rintro g ⟨γ, r⟩ t
    obtain ⟨x, rfl⟩ := hq.surj t
    exact (congrArg b (r x)).trans (deck_act γ x)
  · intro g t h
    obtain ⟨γ, r⟩ := g.property
    obtain ⟨x, rfl⟩ := hq.surj t
    obtain ⟨δ, m, e⟩ := (orb x _).mp (h.symm.trans (r x))
    cases hp.deck_ext e
    refine Subtype.ext (DFunLike.ext _ _ ?_)
    intro t
    obtain ⟨y, rfl⟩ := hq.surj t
    exact (r y).trans ((orb y _).mpr ⟨_, m, rfl⟩).symm
  -- Movers on T via the action on U
  have f (γ : deck (b ∘ q)) : Function.FactorsThrough (q ∘ γ.val) q := by
    intro x y h
    obtain ⟨δ, m, rfl⟩ := (orb x y).mp h
    refine (orb _ _).mpr ⟨_, hN.conj_mem δ m γ, ?_⟩
    change γ.val (δ.val (γ.val.symm (γ.val x))) = _
    rw [Homeomorph.symm_apply_apply]
  intro s t h
  obtain ⟨x, rfl⟩ := hq.surj s
  obtain ⟨y, rfl⟩ := hq.surj t
  obtain ⟨γ, rfl⟩ := hp.transitive (x := x) (y := y) h
  obtain ⟨g, hg, r⟩ := desc_map o (o.continuous.comp γ.val.continuous) (f γ)
  obtain ⟨k, hk, s⟩ := desc_map o (o.continuous.comp γ.val.symm.continuous) (f γ⁻¹)
  simp only [Function.comp_apply] at r s
  have a : Function.LeftInverse k g := by
    intro t
    obtain ⟨x, rfl⟩ := hq.surj t
    rw [r, s, Homeomorph.symm_apply_apply]
  have a' : Function.LeftInverse g k := by
    intro t
    obtain ⟨x, rfl⟩ := hq.surj t
    rw [s, r, Homeomorph.apply_symm_apply]
  exact ⟨⟨⟨⟨g, k, a, a'⟩, hg, hk⟩, γ, r⟩, r x⟩

lemma ker_iff (hb : Reg b) (ψ : deck p →* deck b)
    (act : ∀ (γ : deck p) x, q (γ.val x) = (ψ γ).val (q x))
    (γ : deck p) (x : U) :
    γ ∈ ψ.ker ↔ q (γ.val x) = q x :=
  ⟨fun h => by rw [act, show ψ γ = 1 from h]; rfl,
    fun e => hb.deck_ext ((act γ x).symm.trans e)⟩

lemma fiber (hp : Reg p) (hb : Reg b) (ψ : deck p →* deck b) (eqn : b ∘ q = p)
    (act : ∀ (γ : deck p) x, q (γ.val x) = (ψ γ).val (q x)) (x y : U) :
    q x = q y ↔ ∃ γ ∈ ψ.ker, γ.val x = y := by
  subst p
  constructor
  · intro e
    obtain ⟨γ, rfl⟩ := hp.transitive (x := x) (y := y) (congrArg b e)
    exact ⟨γ, (hb.ker_iff ψ act γ x).mpr e.symm, rfl⟩
  · rintro ⟨γ, m, rfl⟩
    exact ((hb.ker_iff ψ act γ x).mp m).symm

/-- Existence of kernel covers. -/
lemma intermediate (hp : Reg p) (N : Subgroup (deck p)) [N.Normal] :
    ∃ (T : Type) (_ : TopologicalSpace T) (q : U → T) (b : T → S)
      (ψ : deck p →* deck b), Reg q ∧ Reg b ∧ b ∘ q = p ∧
      (∀ (γ : deck p) x, q (γ.val x) = (ψ γ).val (q x)) ∧
      Function.Surjective ψ ∧ ψ.ker = N := by
  have := hp.connected
  let q := Quotient.mk (MulAction.orbitRel N U)
  have : ContinuousConstSMul N U := ⟨fun γ => γ.val.val.continuous⟩
  have o : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  have orb (x y : U) : q x = q y ↔ ∃ γ ∈ N, γ.val x = y := by
    rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply]
    exact ⟨fun ⟨γ, h⟩ => ⟨γ.val, γ.property, h⟩, fun ⟨γ, m, h⟩ => ⟨⟨γ, m⟩, h⟩⟩
  have pf : Function.FactorsThrough p q := by
    intro x y h
    obtain ⟨γ, -, rfl⟩ := (orb x y).mp h
    exact (deck_act γ x).symm
  obtain ⟨b, -, eb⟩ := desc_map o hp.cover.continuous pf
  have e : b ∘ q = p := funext eb
  have rq : Reg q := by
    apply reg_of_factor hp o e
    intro x y h
    obtain ⟨γ, m, g⟩ := (orb x y).mp h
    exact ⟨⟨γ.val, fun z => ((orb z _).mpr ⟨γ, m, rfl⟩).symm⟩, g⟩
  have rb := reg_base hp N rq e orb
  obtain ⟨ψ, act, surj⟩ := hp.descend rb o.continuous o.surjective e
  refine ⟨_, _, q, b, ψ, rq, rb, e, act, surj, ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  ext γ
  rw [rb.ker_iff ψ act γ x, eq_comm, orb]
  exact ⟨fun ⟨_, m, h⟩ => hp.deck_ext h ▸ m, fun m => ⟨γ, m, rfl⟩⟩

lemma fibers_finite (hp : Reg p) [Finite (deck p)] (x : S) : (p ⁻¹' {x}).Finite := by
  obtain ⟨u, rfl⟩ := hp.surj x
  exact Finite.of_equiv _ (hp.quotient.fiberEquivGroup ⟨u, rfl⟩).symm

end Reg

namespace DeckQuotients

theorem small [T2Space S] (hp : Reg p) (N : Subgroup (deck p)) [N.FiniteIndex] :
    ∃ (T : Type) (_ : TopologicalSpace T) (b : T → S) (q : U → T) (d : ℕ),
      T2Space T ∧ Reg b ∧ Reg q ∧ 0 < d ∧ (∀ x, (b ⁻¹' {x}).ncard = d) ∧
      (∀ x, b (q x) = p x) ∧ (∀ x y, q x = q y → ∃ γ ∈ N, γ.val x = y) := by
  obtain ⟨T, _, q, b, ψ, rq, rb, e, act, surj, k⟩ := hp.intermediate N.normalCore
  have : ψ.ker.FiniteIndex := k.symm ▸ inferInstanceAs N.normalCore.FiniteIndex
  have := Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective ψ surj).toEquiv
  refine ⟨_, _, b, q, _, Curves.Covering.t2Space rb.cover, rb, rq,
    Nat.card_pos, rb.ncard, congrFun e, ?_⟩
  intro x y h
  obtain ⟨γ, m, u⟩ := (hp.fiber rb ψ e act x y).mp h
  exact ⟨γ, N.normalCore_le (k ▸ m), u⟩

open TopologicalSpace

-- Evaluation on based paths lifts continuously to U; thus fibers are countable.
lemma countable_cover [SecondCountableTopology S] [PathConnectedSpace U]
    (hp : IsCoveringMap p) (x : S) : (p ⁻¹' {x}).Countable := by
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  let A := {f : C(unitInterval, S) // f 0 = p u ∧ f 1 = x}
  let H : C(unitInterval × A, S) := ⟨fun a => a.2.val a.1,
    (continuous_subtype_val.comp continuous_snd).eval continuous_fst⟩
  let c := ContinuousMap.const A u
  have e : ∀ f, H (0, f) = p (c f) := fun f => f.property.1
  let g := hp.liftHomotopy H c e
  let k : A → (p ⁻¹' {x}) := fun f => ⟨g (1, f),
    (congrFun (hp.liftHomotopy_lifts H c e) _).trans f.property.2⟩
  have hk : Continuous k :=
    (g.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have sk : Function.Surjective k := by
    intro y
    let γ := PathConnectedSpace.somePath u y.val
    let f : A := ⟨⟨_, hp.continuous.comp γ.continuous⟩,
      congrArg p γ.source, (congrArg p γ.target).trans y.property⟩
    have r : (fun t => g (t, f)) = γ :=
      hp.eq_of_comp_eq (g.continuous.comp (continuous_id.prodMk continuous_const)) γ.continuous
        (funext fun t => congrFun (hp.liftHomotopy_lifts H c e) (t, f)) 0
        ((hp.liftHomotopy_zero H c e f).trans γ.source.symm)
    exact ⟨f, Subtype.ext ((congrFun r 1).trans γ.target)⟩
  have := LindelofSpace.of_continuous_surjective hk sk
  have := (hp x).1
  exact countable_coe_iff.mp countable_of_Lindelof_of_discrete

-- Adapted from OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Surface.FreePunctured private lemma `second`
-- (for compact base there).
lemma second [SecondCountableTopology S] (hp : IsCoveringMap p)
    (c : ∀ x, (p ⁻¹' {x}).Countable) : SecondCountableTopology U := by
  have h (x : S) : ∃ V, x ∈ V ∧ IsOpen V ∧ SecondCountableTopology (p ⁻¹' V) := by
    obtain ⟨d, V, m, o, _, e, _⟩ := hp x
    have := (c x).to_subtype
    exact ⟨V, m, o, e.isEmbedding.secondCountableTopology⟩
  choose V m o sec using h
  obtain ⟨A, t, a⟩ := isOpen_iUnion_countable V o
  have := t.to_subtype
  refine secondCountableTopology_of_countable_cover
    (fun i : A => (o i).preimage hp.continuous) (eq_univ_of_forall ?_)
  intro u
  obtain ⟨i, m, h⟩ := mem_iUnion₂.mp ((Set.ext_iff.mp a (p u)).mpr (mem_iUnion.mpr ⟨_, m _⟩))
  exact mem_iUnion.mpr ⟨⟨i, m⟩, h⟩

lemma proper (hp : IsCoveringMap p) (c : ∀ x, (p ⁻¹' {x}).Finite) : IsProperMap p :=
  Curves.FinCovering.proper ⟨hp, fun x => (c x).to_subtype⟩

lemma t2 [T2Space S] (hp : IsCoveringMap p) : T2Space U := Curves.Covering.t2Space hp

lemma ncard (hp : IsCoveringMap p) {x y} (j : Joined x y) :
    (p ⁻¹' {x}).ncard = (p ⁻¹' {y}).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective _ (hp.monodromy_bijective (.mk j.somePath)))

lemma ncard_on {s : Set S} (hp : IsCoveringMapOn p s) [PathConnectedSpace s] {x y}
    (hx : x ∈ s) (hy : y ∈ s) : (p ⁻¹' {x}).ncard = (p ⁻¹' {y}).ncard := by
  have e (z : S) (hz : z ∈ s) :
      ((s.restrictPreimage p) ⁻¹' {⟨z, hz⟩}).ncard = (p ⁻¹' {z}).ncard := by
    refine BijOn.ncard_eq (f := Subtype.val) ⟨?_, Subtype.val_injective.injOn, ?_⟩
    · intro u hu
      exact congrArg Subtype.val (show s.restrictPreimage p u = ⟨z, hz⟩ from hu)
    · rintro u (rfl : p u = z)
      exact ⟨⟨u, hz⟩, rfl, rfl⟩
  rw [← e x hx, ← e y hy]
  exact ncard (hp.isCoveringMap_restrictPreimage s) (PathConnectedSpace.joined ..)

end DeckQuotients

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
