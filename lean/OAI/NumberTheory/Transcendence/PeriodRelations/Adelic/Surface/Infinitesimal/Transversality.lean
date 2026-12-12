module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Deformation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Kernel
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Variation
public import OAI.NumberTheory.Transcendence.Geo.Betti.FinitePt
import OAI.NumberTheory.Transcendence.Groups.Affine.Units

/-!
# Real coordinates and transversality

Switch on a patch from marked complex cohomology to intrinsic
real cohomology and the primitive coordinates in the variation statement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal

open AlgebraicGeometry MumfordTate H CI Function Cell Betti Filter Topology Module

variable [LocalKit] {n : Deg}

omit [LocalKit] in
lemma indep_change {I K k U V : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    {f : U →ₗ[k] V} (h : IsBaseChange K f)
    {x : I → U} (i : LinearIndependent k x) :
    LinearIndependent K (f ∘ x) := by
  have t := i.linearIndepOn_id
  let j (a : I) : t.extend (Set.subset_univ _) :=
    ⟨x a, t.subset_extend _ (Set.mem_range_self a)⟩
  have he : f ∘ x = h.basis (Basis.extend t) ∘ j := by
    ext a
    rw [comp_apply, comp_apply, h.basis_apply, Basis.extend_apply_self]
  rw [he]
  exact (h.basis _).linearIndependent.comp _ fun _ _ e =>
    i.injective (congrArg Subtype.val e)

omit [LocalKit] in
lemma d_ne (n : Deg) : (n.d : ℝ) ≠ 0 := by
  have : 0 < n.d := Nat.lt_of_lt_of_le (by decide) n.ge
  positivity

/-! ## Moves -/
variable (P : n.Inter) {s t : n.Space}

omit [LocalKit] in
def compose {u : n.Space} (a : P.Move s t) (b : P.Move t u) : P.Move s u where
  e := a.e.trans b.e
  integral x := (b.integral _).trans (a.integral _)
  map_h := by rw [LinearEquiv.trans_apply, a.map_h, b.map_h]
  pairing x y := by simp [a.pairing, b.pairing]

variable (W : ArchWindow n.fmt)

lemma carryH (hs : n.eqn s ∈ W.U) (ht : n.eqn t ∈ W.U) :
    (W.between hs ht).map ℝ 2 (P.h s) = P.h t := by
  obtain ⟨h,-,e⟩ := P.extendsPP
  rw [e s (W.good hs), e t (W.good ht), Deg.ambient, Deg.ambient,
    ← W.ambient_inclusion hs, ← W.ambient_inclusion ht,
    pullH_comp_apply, pullH_comp_apply]
  exact W.between_onto hs ht _ _ _

def between (hs : n.eqn s ∈ W.U) (ht : n.eqn t ∈ W.U) : P.Move s t where
  e := (W.between hs ht).map ℝ 2
  map_h := carryH P W hs ht
  integral x := by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := ((W.between hs ht).map ℤ 2).surjective y
      exact ⟨z, ((W.between hs ht).map ℝ 2).injective
        (((W.between hs ht).extend z).trans hy)⟩
    · rintro ⟨y,rfl⟩; exact ⟨_, ((W.between hs ht).extend y).symm⟩
  pairing x y := by
    apply (div_left_inj' (d_ne n)).mp
    refine smul_left_injective ℝ (P.nonzero t (W.good ht)) ?_
    beta_reduce
    rw [← P.by_cup t (W.good ht)]
    unfold cup2
    rw [← carryH P W hs ht, ← CupIso.cup, ← CupIso.cup,
      ← map_smul, ← P.by_cup s (W.good hs)]

theorem move (hs : n.Good s) (ht : n.Good t) : Nonempty (P.Move s t) := by
  let good : Set n.Space := {s | n.Good s}
  have : PreconnectedSpace good := isPreconnected_iff_preconnectedSpace.mp
    (n.eqn.toHomeomorph.isPreconnected_preimage.mpr (FamilySpec.isPreconnected _))
  have loc : IsLocallyConstant (fun x : good => Nonempty (P.Move s x)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    obtain ⟨W,h⟩ := exists_window x.prop
    have hx := mem_of_mem_nhds h
    filter_upwards [(n.eqn.continuous.comp continuous_subtype_val).continuousAt h] with y hy
    exact propext ⟨fun ⟨a⟩ => ⟨compose P a (between P W hy hx)⟩,
      fun ⟨a⟩ => ⟨compose P a (between P W hx hy)⟩⟩
  obtain ⟨W,h⟩ := exists_window hs
  have hx := mem_of_mem_nhds h
  exact (loc.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨t,ht⟩).mp ⟨between P W hx hx⟩

variable {f : Form n} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Vector in complex coordinates has rational entries. -/
def rational (x : ι → ℂ) := ∀ i, ∃ q : ℚ, (q : ℂ) = x i

namespace Patch
variable (p : Patch n f ι)

def toC : (ι → ℂ) ≃ₗ[ℂ] cohom ℂ (f.scheme.pt idC) 2 :=
  (LinearEquiv.ofBijective _ p.here.r.bijective_B).trans (singleB ..)

lemma fil (x) : p.toC x ∈ filOne f.scheme ↔ x ∈ p.F1 := by
  rw [p.here_mem]
  constructor
  · rintro ⟨y,hy,e⟩
    exact (show y = p.here.r.B x from (singleB ..).injective e) ▸ hy
  · exact fun h => ⟨_, h, rfl⟩

include p in
lemma fil_dim : finrank ℂ (_ ⧸ filOne f.scheme) = n.p := by
  have : p.F1.map p.toC.toLinearMap = filOne f.scheme := by
    apply le_antisymm
    · rintro _ ⟨x,h,rfl⟩; exact (p.fil _).mpr h
    · rintro x h
      obtain ⟨x,rfl⟩ := p.toC.surjective x
      exact ⟨_, (p.fil _).mp h, rfl⟩
  exact (Submodule.Quotient.equiv _ _ _ this).finrank_eq.symm.trans p.dim_quot

include p in
lemma real_dim : finrank ℝ (H2 f.scheme) = Fintype.card ι := by
  rw [← (isBaseChange_extendH_pt ℝ ℂ f.scheme idC 2).finrank_eq, ← p.toC.finrank_eq,
    finrank_fintype_fun_eq_card]

def coord : H2 f.scheme →ₗ[ℝ] ι → ℂ :=
  (p.toC.symm.toLinearMap.restrictScalars ℝ) ∘ₗ extendH ℝ ℂ _ 2

lemma toC_coord (x) : p.toC (p.coord x) = extendH ℝ ℂ _ 2 x :=
  LinearEquiv.apply_symm_apply ..

lemma coord_fil (x) : x ∈ hdg f.scheme ↔ p.coord x ∈ p.F1 := by
  rw [← p.fil, p.toC_coord]; rfl

lemma coord_inj : Injective p.coord :=
  p.toC.symm.injective.comp (extendH_injective ..)

lemma coord_indep {I : Type} {x : I → H2 f.scheme} (h : LinearIndependent ℝ x) :
    LinearIndependent ℂ (p.coord ∘ x) :=
  (indep_change (isBaseChange_extendH_pt ℝ ℂ _ _ _) h).map'
    p.toC.symm.toLinearMap (LinearMap.ker_eq_bot.mpr p.toC.symm.injective)

def qb := p.here.r.b.map (singleB ..)

def rb := (isBaseChange_extendH_pt ℚ ℝ f.scheme idC 2).basis p.qb

lemma coord_rb (i) : p.coord (p.rb i) = Pi.single i 1 := by
  apply p.toC.injective
  rw [p.toC_coord, rb, IsBaseChange.basis_apply, extendH_extendH, qb,
    Basis.map_apply]
  change _ = singleB _ _ _ _ (p.here.r.B (Pi.single i 1))
  rw [Frames.B_single]
  exact (singleB_castB ..).symm

lemma coord_sum (c : ι → ℝ) (i) :
    p.coord (∑ j, c j • p.rb j) i = c i := by
  simp [p.coord_rb, Finset.sum_apply, Pi.single_apply]

lemma coord_real (x) : star (p.coord x) = p.coord x := by
  rw [← p.rb.sum_repr x]
  funext i
  rw [Pi.star_apply, p.coord_sum]
  exact Complex.conj_ofReal ..

lemma coord_onto {v : ι → ℂ} (h : star v = v) :
    ∃ x, p.coord x = v :=
  ⟨_, funext fun i =>
    (p.coord_sum (fun j => (v j).re) i).trans
      (Complex.conj_eq_iff_re.mp (congrFun h i))⟩

lemma coord_rat (x) : rational (p.coord (extendH ℚ ℝ _ 2 x)) := by
  rw [← p.qb.sum_repr x]
  have : extendH ℚ ℝ _ 2 (∑ i, p.qb.repr x i • p.qb i) =
      ∑ i, (p.qb.repr x i : ℝ) • p.rb i := by
    simp only [map_sum, map_smul, rb, IsBaseChange.basis_apply, Rat.cast_smul_eq_qsmul]
  rw [this]
  intro i
  exact ⟨p.qb.repr x i, by rw [p.coord_sum, Complex.ofReal_ratCast]⟩

lemma coord_lattice {x} (h : x ∈ lattice f.scheme) : rational (p.coord x) := by
  obtain ⟨y,rfl⟩ := h
  erw [← extendH_extendH ℚ]
  exact p.coord_rat _

variable {g : Form n}

lemma between_B (h : p.W.U ∈ 𝓝 g) (v) :
    (p.W.between p.self (p.atForm g h).self).cellMap ℂ n.fmt.m (p.here.r.B v) =
      (p.atForm g h).here.r.B v := by
  erw [here, ← p.M.match_basis, ArchWindow.between_sample]
  exact p.M.match_basis ..

lemma between_toC (h : p.W.U ∈ 𝓝 g) (v) :
    (p.W.between p.self (p.atForm g h).self).map ℂ 2 (p.toC v) =
      (p.atForm g h).toC v := by
  change _ = singleB _ _ _ _ ((p.atForm g h).here.r.B v)
  rw [← p.between_B, CupIso.cellMap_apply]
  rfl

lemma between_coord (h : p.W.U ∈ 𝓝 g) (x) :
    (p.atForm g h).coord ((p.W.between p.self (p.atForm g h).self).map ℝ 2 x) = p.coord x := by
  apply (p.atForm g h).toC.injective
  rw [toC_coord, ← between_toC, toC_coord, CupIso.extend]

lemma between_b (h : p.W.U ∈ 𝓝 g) (i) :
    (p.W.between p.self (p.atForm g h).self).cellMap ℚ n.fmt.m (p.here.r.b i) =
      (p.atForm g h).here.r.b i := by
  apply castB_injective _ _ _ ℚ ℂ
  rw [CupIso.cast]
  have := p.between_B h (Pi.single i 1)
  rw [Frames.B_single, Frames.B_single] at this
  exact this

lemma real_f1 {v : ι → ℂ} (h : star v = v) : v ∈ p.F1 ↔ v ∈ p.H11 := by
  rw [← p.stack_ker]
  change _ ↔ (v ∈ p.F1 ∧ star v ∈ p.F1)
  rw [h, and_self]

lemma coord_hdg (x) : x ∈ hdg f.scheme ↔ p.coord x ∈ p.H11 := by
  rw [p.coord_fil, p.real_f1 (p.coord_real _)]

end Patch

include P in
theorem dimensions (hs : n.Good s) :
    finrank ℝ (H2 (n.X s)) = n.b + 1 ∧
    finrank ℂ (_ ⧸ filOne (n.X s)) = n.p := by
  constructor
  · let t := n.eqn.symm (fermat n)
    have e : n.eqn t = fermat n := n.eqn.apply_symm_apply _
    have ht : n.Good t := by rw [Deg.Good, e]; exact good_fermat _
    obtain ⟨m,⟨p⟩⟩ := patch ht
    exact (move P hs ht).some.e.finrank_eq.trans
      (p.real_dim.trans (p.dim_rich (e.symm ▸ rich_fermat n)))
  · obtain ⟨m,⟨p⟩⟩ := patch hs
    exact p.fil_dim

open Groups

omit [LocalKit] in
lemma target_dim : finrank ℂ n.Target = n.p := by
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin]

namespace Patch.Equations
variable {p : Patch n f ι} {L : Form n → (ι → ℂ) →L[ℂ] n.Target}

def obstruction (L : Form n → (ι → ℂ) →L[ℂ] n.Target) (f : Form n) :
    (ι → ℂ) →ₗ[ℂ] Form n →ₗ[ℂ] n.Target where
  toFun x := dAt f L x
  map_add' x y := LinearMap.ext fun v => map_add (fderiv ℂ L f v) x y
  map_smul' a x := LinearMap.ext fun v => map_smul (fderiv ℂ L f v) a x

lemma transversal_real (h : p.Equations L) (rich : Rich n f) :
    ∃ x ∈ hdg f.scheme, Surjective (obstruction L f (p.coord x)) := by
  obtain ⟨x,r,-⟩ := p.rich_lift rich
  let v (z : ℂ) := z • x.val + (1-z) • star x.val
  have rv : VRegular v := (vRegular_const.smul regular_id).add
    (vRegular_const.smul (regular_const.sub regular_id))
  have i : Surjective (obstruction L f (v 1)) := by
    rw [show v 1 = x.val by simp [v]]
    exact h.rich_surj target_dim x r
  obtain ⟨D,rD,ne,good⟩ := test_injective ((rv.map (obstruction L f)).map Dual.transpose) 1
    (LinearMap.dualMap_injective_iff.mpr i)

  let z (t : ℝ) : ℂ := ⟨1/2,t⟩
  have hz : Injective z := fun _ _ e => congrArg Complex.im e
  have mem : 1 ∈ zClosure (Set.range z) := by
    rw [zClosure_eq_univ_of_infinite (Set.infinite_range_of_injective hz)]
    trivial
  obtain ⟨t,ht⟩ : ∃ t, D (z t) ≠ 0 := by
    by_contra! eq
    apply ne
    refine rD.eqOn_zClosure regular_const ?_ mem
    rintro _ ⟨t,rfl⟩; exact eq t

  have bar : star (z t) = 1-z t := by apply Complex.ext <;> norm_num [z]
  have real : star (v (z t)) = v (z t) := by
    unfold v
    rw [star_add, star_smul, star_smul, star_star, star_sub, star_one, bar, sub_sub_cancel, add_comm]
  obtain ⟨y,hy⟩ := p.coord_onto real
  refine ⟨y, ?_⟩
  rw [p.coord_hdg, hy]
  refine ⟨p.H11.add_mem (p.H11.smul_mem _ x.prop) (p.H11.smul_mem _ ?_),
    LinearMap.dualMap_injective_iff.mp (good _ ht)⟩
  change x.val ∈ conjSub p.H11
  rw [p.conj_piece]
  exact x.prop

lemma obstruction_kernel (h : p.Equations L) (x : ι → ℂ)
    (hx : x ∈ p.H11) (zx : obstruction L f x = 0) (ne : x ≠ 0)
    (y : ι → ℂ) (hy : y ∈ p.H11) (zy : obstruction L f y = 0) :
    ∃ c : ℂ, c • x = y := by
  let u : LinearMap.ker p.lam := ⟨⟨_,hx⟩, h.lam_zero _ (LinearMap.congr_fun zx)⟩
  let v : LinearMap.ker p.lam := ⟨⟨_,hy⟩, h.lam_zero _ (LinearMap.congr_fun zy)⟩
  have nu : u ≠ 0 := fun e => ne (congrArg (fun a => a.1.1) e)
  obtain ⟨c,e⟩ := (finrank_eq_one_iff_of_nonzero' u nu).mp p.ker_lam v
  exact ⟨c, congrArg (fun a => a.1.1) e⟩

omit [LocalKit] in
lemma joint {I E V : Type*}
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] ℂ)
    {ℓ : I → E →ₗ[ℂ] V} (h : LinearIndependent ℂ ℓ) :
    Surjective (fun x i => ℓ i x) := by
  let b : (E →ₗ[ℂ] V) ≃ₗ[ℂ] Dual ℂ E := LinearEquiv.arrowCongr (.refl ..) e
  have g := h.map' b.toLinearMap b.ker
  intro y
  obtain ⟨z,hz⟩ := ((Finsupp.linearCombination ℂ (e ∘ y)).comp g.repr).exists_extend
  obtain ⟨x,rfl⟩ := (evalEquiv ℂ E).surjective z
  refine ⟨x, funext fun i => e.injective ?_⟩
  have t := LinearMap.congr_fun hz ⟨_,Submodule.subset_span (Set.mem_range_self i)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, g.repr_eq_single i _ rfl,
    Finsupp.linearCombination_single, one_smul] at t
  exact t

lemma transversal_four (h : p.Equations L) (hd : n.d = 4)
    {I : Type} (v : Option I → ι → ℂ)
    (hi : LinearIndependent ℂ v) (hv : ∀ i, v i ∈ p.H11)
    (z : obstruction L f (v none) = 0) :
    Surjective (fun t i => obstruction L f (v (some i)) t) := by
  obtain ⟨hi',hn⟩ := linearIndependent_option.mp hi
  refine joint (.ofFinrankEq _ _ ?_) (hi'.map (f := obstruction L f) ?_)
  · rw [target_dim, finrank_self, Deg.p, hd]; decide
  have le : Submodule.span ℂ (Set.range (v ∘ some)) ≤ p.H11 :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hv _)
  refine Submodule.disjoint_def.mpr fun y hy hy' => ?_
  obtain ⟨c,rfl⟩ := h.obstruction_kernel _ (hv _) z (hi.ne_zero _) y (le hy) hy'
  by_cases co : c = 0
  · rw [co, zero_smul]
  · exact (hn ((Submodule.smul_mem_iff _ co).mp hy)).elim

end Patch.Equations

/-- Primitive coordinates as in `Center`. -/
structure Prim (s : n.Space) where
  map : n.V →ₗ[ℝ] H2 (n.X s)
  inj : Injective map
  range : LinearMap.range map = LinearMap.ker (P.B s (P.h s))
  integral : ∀ i, map (Pi.single i 1) ∈ lattice (n.X s)

namespace Prim
variable {P}
variable (a : Prim P s) (p : Patch n (n.eqn s) ι)
    (L : Form n → (ι → ℂ) →L[ℂ] n.Target)

def C : n.V →L[ℝ] (ι → ℂ) := (p.coord ∘ₗ a.map).toContinuousLinearMap

def family : n.Space → n.V →L[ℝ] n.Target :=
  fun t => ((L (n.eqn t)).restrictScalars ℝ).comp (a.C p)

variable {p L} (h : p.Equations L)
include h

open Patch.Equations

lemma diff :
    ContDiffAt ℝ 1 (a.family p L) s ∧
    ∀ v x, fderiv ℝ (a.family p L) s v x =
      obstruction L (n.eqn s) (a.C p x) (n.eqn v) := by
  let A := ((ContinuousLinearMap.compL ℝ _ _ n.Target).flip (a.C p)).comp
    (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ)
  change ContDiffAt ℝ 1 (A ∘ (L ∘ n.eqn)) s ∧
    ∀ v x, fderiv ℝ (A ∘ (L ∘ n.eqn)) s v x = _
  refine ⟨((A.analyticAt _).comp ((h.holo.comp (n.eqn.analyticAt _)).restrictScalars)).contDiffAt, ?_⟩
  intro v x
  rw [(A.hasFDerivAt.comp s
    ((h.holo.differentiableAt.hasFDerivAt.comp s n.eqn.hasFDerivAt).restrictScalars ℝ)).fderiv]
  rfl

lemma hdg_iff (x) :
    a.map x ∈ hdg (n.X s) ↔ a.family p L s x = 0 :=
  (p.coord_fil _).trans (h.ker_here _).symm

variable (P) in
lemma persistence :
    ∀ᶠ t in 𝓝 s, n.Good t ∧
      ∃ T : P.Move s t, ∀ x, T.e x ∈ hdg (n.X t) ↔ L (n.eqn t) (p.coord x) = 0 := by
  filter_upwards [n.eqn.continuous.continuousAt.eventually
    ((eventually_eventually_nhds.mpr p.nb).and h.ker)] with t ht
  let q := p.atForm _ ht.1
  refine ⟨q.good, between P p.W p.self q.self, fun x => ?_⟩
  rw [ht.2, p.atForm_flag _ ht.1, q.coord_fil, ← p.between_coord ht.1]
  rfl

variable (P) in
lemma hyper_zero : obstruction L (n.eqn s) (p.coord (P.h s)) = 0 := by
  have eq : (fun f => L f (p.coord (P.h s))) =ᶠ[𝓝 (n.eqn s)] fun _ => 0 := by
    rw [← n.eqn.map_nhds_eq s, EventuallyEq, eventually_map]
    filter_upwards [persistence P h] with t ht
    obtain ⟨g,T,r⟩ := ht
    exact (r _).mp (T.map_h.symm ▸ P.h_hdg t g)
  have d := (ContinuousLinearMap.apply ℂ n.Target (p.coord (P.h s))).hasFDerivAt.comp _
    h.holo.differentiableAt.hasFDerivAt
  have z := (d.congr_of_eventuallyEq eq.symm).unique (hasFDerivAt_const _ _)
  exact LinearMap.ext fun v => DFunLike.congr_fun z v

lemma one (rich : Rich n (n.eqn s)) :
    ∃ x, x ≠ 0 ∧ a.family p L s x = 0 ∧
      Surjective (fun v => fderiv ℝ (a.family p L) s v x) := by
  obtain ⟨y,hy,surj⟩ := h.transversal_real rich
  let c := P.B s (P.h s) y / n.d
  have hr : y - c • P.h s ∈ LinearMap.range a.map := by
    rw [a.range, LinearMap.mem_ker, map_sub, map_smul, P.square s p.good, smul_eq_mul,
      div_mul_cancel₀ _ (d_ne n), sub_self]
  obtain ⟨x,hx⟩ := hr
  have sx : Surjective (fun v => fderiv ℝ (a.family p L) s v x) := by
    simp_rw [(a.diff h).2]
    change Surjective (obstruction L (n.eqn s) (p.coord (a.map x)) ∘ n.eqn)
    rw [hx, map_sub, map_smul, map_sub, ← Complex.coe_smul, map_smul, hyper_zero P h, smul_zero, sub_zero]
    exact surj.comp n.eqn.surjective
  refine ⟨x, ?_, ?_, sx⟩
  · rintro rfl
    have hp : 0 < n.p := Nat.choose_pos (by have := n.ge; omega)
    obtain ⟨v,hv⟩ := sx (fun _ => 1)
    beta_reduce at hv
    rw [map_zero] at hv
    exact zero_ne_one (congrFun hv ⟨0,hp⟩)
  · rw [← a.hdg_iff h, hx]
    exact (hdg _).sub_mem hy ((hdg _).smul_mem _ (P.h_hdg s p.good))

omit h in
def plus (p : Patch n (n.eqn s) ι) {I : Type} (x : I → n.V) (j : Option I) : ι → ℂ :=
  p.coord (j.casesOn' (P.h s) (a.map ∘ x))

omit h in
lemma plus_indep (p : Patch n (n.eqn s) ι) {I : Type} {x : I → n.V}
    (hi : LinearIndependent ℝ x) :
    LinearIndependent ℂ (a.plus p x) := by
  have sub : Submodule.span ℝ (Set.range (a.map ∘ x)) ≤ LinearMap.range a.map :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)
  refine p.coord_indep ((hi.map' a.map (LinearMap.ker_eq_bot.mpr a.inj)).option fun e => ?_)
  have m := sub e
  rw [a.range, LinearMap.mem_ker, P.square s p.good] at m
  exact d_ne n m

lemma quartic (hd : n.d = 4) (k : ℕ) (x : Fin k → n.V)
    (hi : LinearIndependent ℝ x) (hk : ∀ i, a.family p L s (x i) = 0) :
    Surjective (fun v i => fderiv ℝ (a.family p L) s v (x i)) := by
  simp_rw [(a.diff h).2]
  refine (h.transversal_four hd _ (a.plus_indep p hi) ?_ (hyper_zero P h)).comp n.eqn.surjective
  rintro (_|i)
  · exact (p.coord_hdg _).mp (P.h_hdg s p.good)
  · exact (p.coord_hdg _).mp ((a.hdg_iff h _).mpr (hk i))

end Prim

/-! ## Rank criterion -/

variable (M : (ι → ℂ) →L[ℂ] n.Target)

/-- Stack a matrix with its conjugate to compute rank on the real form. -/
def stack : (ι → ℂ) →ₗ[ℂ] n.Target × n.Target where
  toFun v := (M v, star (M (star v)))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def RankBound : Prop :=
  ∀ (I : Type) [Fintype I] (v : I → ι → ℂ), (∀ i, rational (v i)) →
    2 * n.p * finrank ℂ (Submodule.span ℂ (Set.range v)) ≤
      n.b * finrank ℂ ((Submodule.span ℂ (Set.range v)).map (stack M)) + 2 * n.p

def PeriodEntries : Prop :=
  ∀ i j, M (Pi.single i 1) j ∈ KZ.periodField

structure Criterion (p : Patch n f ι) (M : (ι → ℂ) →L[ℂ] n.Target) : Prop where
  rich : Rich n f
  ker : ∀ x, M x = 0 ↔ x ∈ p.F1
  entries : PeriodEntries M
  rank : RankBound M

omit [LocalKit] [Fintype ι] [DecidableEq ι] in
lemma stack_dim {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {I : Type} (v : I → ι → ℂ) (r : ∀ i, star (v i) = v i)
    (g : V →ₗ[ℝ] n.Target) (hv : ∀ i, M (v i) ∈ LinearMap.range g) :
    finrank ℂ ((Submodule.span ℂ (Set.range v)).map (stack M)) ≤ finrank ℝ V := by
  let G : V →ₗ[ℝ] n.Target × n.Target :=
    g.prod ((starLinearEquiv ℝ).toLinearMap ∘ₗ g)
  let b := finBasis ℝ V
  let S := Submodule.span ℂ (Set.range (G ∘ b))
  have bound : finrank ℂ S ≤ finrank ℝ V := by
    exact (finrank_range_le_card _).trans (Fintype.card_fin _).le
  refine le_trans (Submodule.finrank_mono ?_) bound
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hx⟩ := hv i
  change (M (v i), star (M (star (v i)))) ∈ S
  rw [r, ← hx]
  change G x ∈ S
  rw [← b.sum_repr x, map_sum]
  refine S.sum_mem fun j _ => ?_
  rw [map_smul]
  exact S.smul_of_tower_mem _ (Submodule.subset_span (Set.mem_range_self j))

omit [LocalKit] in
lemma PeriodEntries.val {M : (ι → ℂ) →L[ℂ] n.Target} (h : PeriodEntries M)
    {x} (hx : rational x) (j) : M x j ∈ KZ.periodField := by
  have e : ∑ i, x i • Pi.single i (1 : ℂ) = x := by
    funext; simp [Finset.sum_apply, Pi.single_apply]
  rw [← e, map_sum, Finset.sum_apply]
  refine KZ.periodField.sum_mem fun i _ => ?_
  obtain ⟨q,hq⟩ := hx i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hq]
  exact KZ.periodField.mul_mem (SubfieldClass.ratCast_mem _ _) (h i j)

namespace Prim

def liftQ (n : Deg) : (Fin n.b → ℚ) →ₗ[ℚ] n.V :=
  LinearMap.pi (fun i => Algebra.linearMap ℚ ℝ ∘ₗ LinearMap.proj i)

variable {P} (a : Prim P s) (p : Patch n (n.eqn s) ι)

lemma rational_C (v) : rational (a.C p (liftQ n v)) := by
  intro j
  choose q hq using fun i => p.coord_lattice (a.integral i) j
  have e : ∑ i, (v i : ℝ) • Pi.single i (1 : ℝ) = liftQ n v := by
    funext i; simp [Finset.sum_apply, Pi.single_apply, liftQ]
  refine ⟨∑ i, v i * q i, ?_⟩
  rw [← e, map_sum, Finset.sum_apply, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_ratCast, Rat.cast_mul, hq]
  rfl

variable {p} {L : Form n → (ι → ℂ) →L[ℂ] n.Target}

theorem slope (h : Criterion p (L (n.eqn s))) :
    n.regularSlope (a.family p L s) := by
  intro W
  let S := Submodule.span ℝ ((a.family p L s ∘ liftQ n) '' (W : Set (Fin n.b → ℚ)))
  change _ ≤ n.b * finrank ℝ S
  let b := finBasis ℚ W
  let x := liftQ n ∘ W.subtype ∘ b
  have hi : LinearIndependent ℝ x :=
    indep_change (IsBaseChange.pi _ (fun _ => IsBaseChange.linearMap ℚ ℝ))
      (b.linearIndependent.map' W.subtype (Submodule.ker_subtype _))

  have rank := h.rank _ (a.plus p x) (by
    rintro (_|i)
    · exact p.coord_lattice (P.h_lattice s p.good)
    · exact a.rational_C p _)
  rw [finrank_span_eq_card (a.plus_indep p hi), Fintype.card_option,
    Fintype.card_fin, Nat.mul_add, Nat.mul_one] at rank
  refine (Nat.le_of_add_le_add_right rank).trans (Nat.mul_le_mul_left _ ?_)
  apply stack_dim _ _ (fun _ => p.coord_real _) S.subtype
  rintro (_|i)
  · have z := (h.ker _).mpr ((p.coord_fil _).mp (P.h_hdg s p.good))
    exact ⟨0, z.symm⟩
  · rw [Submodule.range_subtype]
    exact Submodule.subset_span ⟨_, (b i).prop, rfl⟩

theorem lgood (hL : p.Equations L) (h : Criterion p (L (n.eqn s))) :
    n.LGood s (a.family p L) where
  c1 := (a.diff hL).1
  one := a.one hL h.rich
  quartic := a.quartic hL
  period i j := h.entries.val (p.coord_lattice (a.integral i)) j
  slope := a.slope h

end Prim

theorem Criterion.center {p : Patch n (n.eqn s) ι} {M}
    (h : Criterion p M) : P.Center s := by
  obtain ⟨L,hL,rfl⟩ := p.equations M h.ker
  intro f i k r
  let a : Prim P s := ⟨f,i,k,r⟩
  refine ⟨_, a.lgood hL h, ?_⟩
  filter_upwards [Prim.persistence P hL] with t ht
  obtain ⟨g,T,m⟩ := ht
  exact ⟨g,T,fun x => m (f x)⟩

def Centers (n : Deg) : Prop :=
  ∃ S, n.IsHilbert S ∧ ∀ s ∈ S,
    ∃ (m : ℕ) (p : Patch n (n.eqn s) (Fin m)) (M : _), Criterion p M

theorem variation (H : ∀ n, Centers n) : Variation := by
  intro n P
  obtain ⟨S,s,h⟩ := H n
  refine ⟨fun _ => dimensions P, fun _ u _ v => move P u v, S, s, fun t ht => ?_⟩
  obtain ⟨m,p,M,c⟩ := h t ht
  exact ⟨p.good,c.center P⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal
