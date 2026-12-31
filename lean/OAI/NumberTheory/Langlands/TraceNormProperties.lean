module

public import OAI.NumberTheory.Langlands.TraceNorm
public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.PlacesFiber
import OAI.NumberTheory.Langlands.PlacesTensor
import OAI.NumberTheory.Langlands.PlaceFamily.TensorNorm
import OAI.NumberTheory.Langlands.Place.Approximation
import OAI.NumberTheory.Langlands.LocalNorm

/-!
# Trace and norm: principal elements, composition and norm-after-map
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M] (g : L →+* M) (f : K →+* L)

namespace Adele

open scoped Langlands.Place.CompAlgebra in
@[simp] theorem trace_algebraMap (x : L) :
    trace f (algebraMap L (Adele L) x) = algebraMap K _ (f.algebraTrace x) := by
  refine DFunLike.ext _ _ fun v => ?_
  rw [trace_apply, algebraMap_apply]
  let := f.toAlgebra
  exact ((v.placeFamily L).map_trace x).symm

open scoped Langlands.Place.CompAlgebra in
@[simp] theorem norm_algebraMap (x : L) :
    norm f (algebraMap L (Adele L) x) = algebraMap K _ (f.algebraNorm x) := by
  refine DFunLike.ext _ _ fun v => ?_
  rw [norm_apply, algebraMap_apply]
  let := f.toAlgebra
  exact ((v.placeFamily L).map_norm x).symm

/-- Convergence in product topology (weaker than adelic topology). -/
@[expose] def CoordTendsto {α : Type*} (x : α → Adele K) (l : Filter α) (y : Adele K) : Prop :=
  ∀ v : Place K, Tendsto (fun a => x a v) l (𝓝 (y v))

theorem exists_coordTendsto (x : Adele K) :
    ∃ l : Filter K, l.NeBot ∧ CoordTendsto (algebraMap K (Adele K)) l x := by
  refine ⟨comap (algebraMap K _) (𝓝 (fun v => x v)), comap_neBot_iff.mpr ?_,
    tendsto_pi_nhds.mp tendsto_comap⟩
  intro s hs
  rw [nhds_pi, Filter.mem_pi'] at hs
  obtain ⟨I, t, ht, hs⟩ := hs
  obtain ⟨_, h, y, rfl⟩ := mem_closure_iff_nhds.mp
    (Place.denseRange_pi _ Subtype.val_injective (fun v : I => x v))
    (Set.univ.pi fun v : I => t v)
    (set_pi_mem_nhds Set.finite_univ (fun v _ => ht v.val))
  exact ⟨y, hs fun v hv => h ⟨v, hv⟩ trivial⟩

namespace CoordTendsto

variable {α ι : Type*} {l : Filter α}

theorem unique [l.NeBot] {x y : α → Adele K} {a b : Adele K} (hx : CoordTendsto x l a)
    (hy : CoordTendsto y l b) (h : ∀ t, x t = y t) : a = b := by
  obtain rfl : x = y := funext h
  exact DFunLike.ext _ _ fun v => tendsto_nhds_unique (hx v) (hy v)

theorem const (x : Adele K) : CoordTendsto (fun _ => x) l x :=
  fun _ => tendsto_const_nhds

theorem mul {x y : α → Adele K} {a b : Adele K} (hx : CoordTendsto x l a)
    (hy : CoordTendsto y l b) : CoordTendsto (fun t => x t * y t) l (a * b) :=
  fun v => (hx v).mul (hy v)

theorem pow {x : α → Adele K} {a} (hx : CoordTendsto x l a) (n : ℕ) :
    CoordTendsto (fun t => x t ^ n) l (a ^ n) :=
  fun v => (hx v).pow n

theorem prod (s : Finset ι) {x : ι → α → Adele K} {a : ι → Adele K}
    (hx : ∀ i ∈ s, CoordTendsto (x i) l (a i)) :
    CoordTendsto (fun t => ∏ i ∈ s, x i t) l (∏ i ∈ s, a i) := by
  intro v
  simp_rw [← eval_apply, map_prod]
  exact tendsto_finsetProd _ (fun i hi => hx i hi v)

theorem sum (s : Finset ι) {x : ι → α → Adele K} {a : ι → Adele K}
    (hx : ∀ i ∈ s, CoordTendsto (x i) l (a i)) :
    CoordTendsto (fun t => ∑ i ∈ s, x i t) l (∑ i ∈ s, a i) := by
  intro v
  simp_rw [← eval_apply, map_sum]
  exact tendsto_finsetSum _ (fun i hi => hx i hi v)

theorem map {x : α → Adele K} {a} (hx : CoordTendsto x l a) :
    CoordTendsto (fun t => Adele.map f (x t)) l (Adele.map f a) := by
  intro w
  simp_rw [map_apply f rfl]
  exact ((Place.continuous_map f rfl).tendsto _).comp (hx _)

theorem trace {x : α → Adele L} {a} (hx : CoordTendsto x l a) :
    CoordTendsto (fun t => trace f (x t)) l (trace f a) := by
  intro v
  simp_rw [trace_apply]
  exact tendsto_finsetSum _ fun w _ =>
    ((RingHom.continuous_algebraTrace (Place.isometry_map f w.property)).tendsto _).comp (hx w)

theorem norm {x : α → Adele L} {a} (hx : CoordTendsto x l a) :
    CoordTendsto (fun t => norm f (x t)) l (norm f a) := by
  intro v
  simp_rw [norm_apply]
  exact tendsto_finsetProd _ fun w _ =>
    ((RingHom.continuous_algebraNorm (Place.isometry_map f w.property)).tendsto _).comp (hx w)

end CoordTendsto

theorem trace_comp (x : Adele M) : trace (g.comp f) x = trace f (trace g x) := by
  obtain ⟨l, ne, hx⟩ := exists_coordTendsto x
  refine (hx.trace _).unique ((hx.trace g).trace f) fun y => ?_
  simp only [trace_algebraMap]
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun _ => rfl
  exact congrArg _ (Algebra.trace_trace (S := L) y).symm

theorem norm_comp (x : Adele M) : norm (g.comp f) x = norm f (norm g x) := by
  obtain ⟨l, ne, hx⟩ := exists_coordTendsto x
  refine (hx.norm _).unique ((hx.norm g).norm f) fun y => ?_
  simp only [norm_algebraMap]
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq fun _ => rfl
  exact congrArg _ (Algebra.norm_norm (S := L)).symm

theorem trace_map_mul (x : Adele K) (y : Adele L) :
    trace f (map f x * y) = x * trace f y := by
  refine DFunLike.ext _ _ fun v => ?_
  rw [trace_apply, RestrictedProduct.mul_apply, trace_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [RestrictedProduct.mul_apply, map_apply f w.property]
  let := (Place.map f w.property).toAlgebra
  exact map_smul (Algebra.trace v.Comp w.val.Comp) (x v) _

theorem trace_map (x : Adele K) : trace f (map f x) = f.degree • x := by
  have h : trace f 1 = f.degree := by
    rw [← map_one (algebraMap L (Adele L)), trace_algebraMap, ← map_natCast (algebraMap K _)]
    let := f.toAlgebra
    congr 1
    change Algebra.trace K L 1 = Module.finrank K L
    simpa using Algebra.trace_algebraMap (S := L) (1 : K)
  rw [← mul_one (map f x), trace_map_mul, h, mul_comm, nsmul_eq_mul]

theorem norm_map (x : Adele K) : norm f (map f x) = x ^ f.degree := by
  obtain ⟨l, ne, hx⟩ := exists_coordTendsto x
  refine ((hx.map f).norm f).unique (hx.pow _) fun y => ?_
  rw [map_algebraMap, norm_algebraMap, ← map_pow]
  let := f.toAlgebra
  exact congrArg _ (Algebra.norm_algebraMap (S := L) y)

omit [NumberField K] in
private theorem degree_id : (RingHom.id K).degree = 1 := by
  change (algebraMap K K).degree = 1
  rw [RingHom.degree_algebraMap, Module.finrank_self]

@[simp] theorem trace_id (x : Adele K) : trace (RingHom.id K) x = x := by
  simpa only [map_id, degree_id, one_smul] using trace_map (RingHom.id K) x

@[simp] theorem norm_id (x : Adele K) : norm (RingHom.id K) x = x := by
  simpa only [map_id, degree_id, pow_one] using norm_map (RingHom.id K) x

end Adele

namespace Idele

@[simp] theorem norm_principal (x : Lˣ) : norm f (principal L x) = principal K (f.normUnits x) := by
  apply Units.ext
  simp

theorem norm_comp (x : Idele M) : norm (g.comp f) x = norm f (norm g x) := by
  apply Units.ext
  simp [Adele.norm_comp]

theorem norm_map (x : Idele K) : norm f (map f x) = x ^ f.degree := by
  apply Units.ext
  simp [Adele.norm_map]

@[simp] theorem norm_id (x : Idele K) : norm (RingHom.id K) x = x := by
  apply Units.ext
  simp

end Idele

namespace IdeleClass

set_option backward.isDefEq.respectTransparency.types false in
theorem norm_mk (x : Idele L) : norm f (mk L x) = mk K (Idele.norm f x) := by
  rw [norm_eq_lift f (by simp), lift_mk]
  rfl

theorem norm_comp (x : IdeleClass M) : norm (g.comp f) x = norm f (norm g x) := by
  obtain ⟨x, rfl⟩ := mk_surjective M x
  rw [norm_mk, norm_mk, norm_mk, Idele.norm_comp]

theorem norm_map (x : IdeleClass K) : norm f (map f x) = x ^ f.degree := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  rw [map_mk, norm_mk, Idele.norm_map, map_pow]

@[simp] theorem norm_id (x : IdeleClass K) : norm (RingHom.id K) x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  rw [norm_mk, Idele.norm_id]

end IdeleClass

namespace Adele

set_option backward.isDefEq.respectTransparency.types false in
theorem map_single (v : Place K) (x : v.Comp) :
    map f (single v x) = ∑ w : v.Fiber f, single w.val (Place.map f w.property x) := by
  refine DFunLike.ext _ _ fun w => ?_
  conv_rhs => rw [← eval_apply, map_sum]; simp only [eval_apply]
  by_cases hw : w.restrict f = v
  · rw [map_apply f hw, single_same, Fintype.sum_eq_single (⟨w, hw⟩ : v.Fiber f), single_same]
    intro u hu
    exact single_of_ne (fun h => hu (Subtype.ext h.symm)) _
  · rw [map_apply f rfl, single_of_ne hw, map_zero]
    refine (Finset.sum_eq_zero fun u _ => single_of_ne ?_ _).symm
    rintro rfl
    exact hw u.property

theorem trace_single {w : Place L} {v : Place K} (h : w.restrict f = v) (x : w.Comp) :
    trace f (single w x) = single v ((Place.map f h).algebraTrace x) := by
  refine DFunLike.ext _ _ fun u => ?_
  rw [trace_apply]
  by_cases hu : u = v
  · subst u
    rw [single_same, Fintype.sum_eq_single (⟨w, h⟩ : v.Fiber f), single_same]
    intro z hz
    rw [single_of_ne (fun e => hz (Subtype.ext e)), map_zero]
  · rw [single_of_ne hu]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [single_of_ne, map_zero]
    rintro rfl
    exact hu (z.property.symm.trans h)

end Adele

namespace Idele

set_option backward.isDefEq.respectTransparency.types false in
theorem map_single (v : Place K) (x : v.Compˣ) :
    map f (single v x) =
      ∏ w : v.Fiber f, single w.val (Units.map (Place.map f w.property).toMonoidHom x) := by
  refine DFunLike.ext _ _ fun w => ?_
  conv_rhs => rw [← eval_apply, map_prod]; simp only [eval_apply]
  by_cases hw : w.restrict f = v
  · rw [map_apply f hw, single_same, Fintype.prod_eq_single (⟨w, hw⟩ : v.Fiber f), single_same]
    intro u hu
    exact single_of_ne (fun h => hu (Subtype.ext h.symm)) _
  · rw [map_apply f rfl, single_of_ne hw, map_one]
    refine (Finset.prod_eq_one fun u _ => single_of_ne ?_ _).symm
    rintro rfl
    exact hw u.property

theorem norm_single {w : Place L} {v : Place K} (h : w.restrict f = v) (x : w.Compˣ) :
    norm f (single w x) = single v ((Place.map f h).normUnits x) := by
  refine DFunLike.ext _ _ fun u => ?_
  rw [norm_apply]
  by_cases hu : u = v
  · subst u
    rw [single_same, Fintype.prod_eq_single (⟨w, h⟩ : v.Fiber f), single_same]
    intro z hz
    rw [single_of_ne (fun e => hz (Subtype.ext e)), map_one]
  · rw [single_of_ne hu]
    refine Finset.prod_eq_one fun z _ => ?_
    rw [single_of_ne, map_one]
    rintro rfl
    exact hu (z.property.symm.trans h)

theorem map_single_equiv (e : K ≃+* L) {w : Place L} {v : Place K}
    (h : w.restrict e.toRingHom = v) (x : v.Compˣ) :
    map e.toRingHom (single v x) = single w (Units.map (Place.map e.toRingHom h).toMonoidHom x) := by
  rw [map_single, Fintype.prod_eq_single (⟨w, h⟩ : v.Fiber e.toRingHom)]
  intro z hz
  exfalso
  apply hz
  have := congrArg (fun v => Place.restrict v e.symm.toRingHom) (z.property.trans h.symm)
  exact Subtype.ext (by simpa [← Place.restrict_comp, Place.restrict_id] using this)

end Idele

namespace IdeleClass

set_option backward.isDefEq.respectTransparency.types false in
theorem map_single (v : Place K) (x : v.Compˣ) :
    map f (single v x) =
      ∏ w : v.Fiber f, single w.val (Units.map (Place.map f w.property).toMonoidHom x) := by
  rw [← mk_single, map_mk, Idele.map_single, map_prod]
  simp_rw [mk_single]

theorem map_single_equiv (e : K ≃+* L) {w : Place L} {v : Place K}
    (h : w.restrict e.toRingHom = v) (x : v.Compˣ) :
    map e.toRingHom (single v x) = single w (Units.map (Place.map e.toRingHom h).toMonoidHom x) := by
  rw [← mk_single, map_mk, Idele.map_single_equiv e h, mk_single]

theorem norm_single {w : Place L} {v : Place K} (h : w.restrict f = v) (x : w.Compˣ) :
    norm f (single w x) = single v ((Place.map f h).normUnits x) := by
  rw [← mk_single, norm_mk, Idele.norm_single f h, mk_single]

end IdeleClass

section

variable (h : K →+* M) {ι : Type*} [Fintype ι] (e : ι → (L →+* M))

theorem Adele.map_trace_of_sum (he : ∀ x, h (f.algebraTrace x) = ∑ i, e i x) (x : Adele L) :
    map h (trace f x) = ∑ i, map (e i) x := by
  obtain ⟨l, ne, hx⟩ := exists_coordTendsto x
  refine ((hx.trace f).map h).unique (CoordTendsto.sum _ (fun i _ => hx.map (e i))) fun y => ?_
  simp only [trace_algebraMap, map_algebraMap, he, map_sum]

/-- Product formula for base change of field norm implies its adelic analogue. -/
theorem Adele.map_norm_of_prod (he : ∀ x, h (f.algebraNorm x) = ∏ i, e i x) (x : Adele L) :
    map h (norm f x) = ∏ i, map (e i) x := by
  obtain ⟨l, ne, hx⟩ := exists_coordTendsto x
  refine ((hx.norm f).map h).unique (CoordTendsto.prod _ (fun i _ => hx.map (e i))) fun y => ?_
  simp only [norm_algebraMap, map_algebraMap, he, map_prod]

theorem Idele.map_norm_of_prod (he : ∀ x, h (f.algebraNorm x) = ∏ i, e i x) (x : Idele L) :
    map h (norm f x) = ∏ i, map (e i) x := by
  apply Units.ext
  rw [map_val, norm_val, Adele.map_norm_of_prod f h e he]
  simp_rw [← map_val]
  exact (map_prod (Units.coeHom (Adele M)) (fun i => map (e i) x) _).symm

theorem IdeleClass.map_norm_of_prod (he : ∀ x, h (f.algebraNorm x) = ∏ i, e i x)
    (x : IdeleClass L) : map h (norm f x) = ∏ i, map (e i) x := by
  obtain ⟨y, rfl⟩ := mk_surjective L x
  rw [norm_mk, map_mk, Idele.map_norm_of_prod f h e he, map_prod]
  simp only [map_mk]

end

end OAI.NumberTheory.Langlands
