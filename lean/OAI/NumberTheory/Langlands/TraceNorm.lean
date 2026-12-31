module

public import OAI.NumberTheory.Langlands.AdeleMap
public import OAI.NumberTheory.Langlands.RingHom.RingNorm
import OAI.NumberTheory.Langlands.LocalNorm
import OAI.NumberTheory.Langlands.RestrictedProduct.Fiber

/-!
# Trace and norm on adeles

For an explicit embedding `f`, local component at `v` is the sum/product over
places `w` above `v` of trace/norm along `Place.map f`. Compatibility with
global trace/norm is proved separately using the local tensor decomposition;
descent to idele classes also uses this compatibility.
-/

public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (f : K →+* L)

namespace Place

open Analysis.Langlands

theorem trace_mem_ring {v : Place K} {w : Place L} (h : w.restrict f = v)
    {x : w.Comp} (hx : x ∈ w.ring) : (map f h).algebraTrace x ∈ v.ring := by
  subst v
  cases w with
  | infinite _ => trivial
  | finite w =>
    have : IsUltrametricDist ((finite w).restrict f).Comp :=
      inferInstanceAs (IsUltrametricDist (w.restrict f).Comp)
    change ‖_‖ ≤ 1
    exact (RingHom.norm_algebraTrace_le (isometry_map f rfl) x).trans hx

theorem norm_mem_ring {v : Place K} {w : Place L} (h : w.restrict f = v)
    {x : w.Comp} (hx : x ∈ w.ring) : (map f h).algebraNorm x ∈ v.ring := by
  subst v
  cases w with
  | infinite _ => trivial
  | finite w =>
    let := normedAlgebraOfIsometry _ (isometry_map (w := w.toPlace) f rfl)
    change ‖Algebra.norm (w.toPlace.restrict f).Comp x‖ ≤ 1
    rw [norm_algebra_norm]
    exact pow_le_one₀ (norm_nonneg _) hx

end Place

namespace Adele

local notation "W" v => {w : Place L // Place.restrict w f = v}

private def push (F : (v : Place K) → Adele L → v.Comp)
    (hint : ∀ v (x : Adele L), (∀ w : W v, x w ∈ w.val.ring) → F v x ∈ v.ring)
    (hc : ∀ v, Continuous (F v)) :
    C(Adele L, Adele K) where
  toFun x := ⟨fun v => F v x,
    (RestrictedProduct.eventually_fiber (fun w => w.restrict f) x.eventually).mono
      (fun v => hint v x)⟩
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine RestrictedProduct.tendsto (fun v => (hc v).tendsto x) ?_
    exact (RestrictedProduct.eventually_prod_fiber (fun w : Place L => w.restrict f)
      (p := fun (y : Adele L) w => y w ∈ w.ring)
      (RestrictedProduct.eventually_nhds_prod Place.isOpen_ring x)).mono
      (fun _ => hint _ _)

private def traceMap : C(Adele L, Adele K) :=
  push f
    (fun v x => ∑ w : W v, (Place.map f w.property).algebraTrace (x w))
    (fun _ _ h => sum_mem (fun w _ => Place.trace_mem_ring f w.property (h w)))
    (fun _ => continuous_finsetSum _ fun w _ =>
      (RingHom.continuous_algebraTrace (Place.isometry_map f w.property)).comp
        (continuous_eval w.val))

private theorem traceMap_apply (x : Adele L) (v : Place K) :
    traceMap f x v = ∑ w : W v, (Place.map f w.property).algebraTrace (x w) := rfl

/-- Adelic trace. -/
def trace : Adele L →ₜ+ Adele K where
  toFun := traceMap f
  map_zero' := DFunLike.ext _ _ (fun v => by simp [traceMap_apply])
  map_add' x y := DFunLike.ext _ _ (fun v => by simp [traceMap_apply, Finset.sum_add_distrib])
  continuous_toFun := (traceMap f).continuous

theorem trace_apply (x : Adele L) (v : Place K) :
    trace f x v = ∑ w : W v, (Place.map f w.property).algebraTrace (x w) := by rfl

private def normMap : C(Adele L, Adele K) :=
  push f
    (fun v x => ∏ w : W v, (Place.map f w.property).algebraNorm (x w))
    (fun _ _ h => prod_mem (fun w _ => Place.norm_mem_ring f w.property (h w)))
    (fun _ => continuous_finsetProd _ fun w _ =>
      (RingHom.continuous_algebraNorm (Place.isometry_map f w.property)).comp
        (continuous_eval w.val))

private theorem normMap_apply (x : Adele L) (v : Place K) :
    normMap f x v = ∏ w : W v, (Place.map f w.property).algebraNorm (x w) := rfl

/-- Adelic norm. -/
def norm : Adele L →ₜ* Adele K where
  toFun := normMap f
  map_one' := DFunLike.ext _ _ (fun v => by simp [normMap_apply])
  map_mul' x y := DFunLike.ext _ _ (fun v => by simp [normMap_apply, Finset.prod_mul_distrib])
  continuous_toFun := (normMap f).continuous

theorem norm_apply (x : Adele L) (v : Place K) :
    norm f x v = ∏ w : W v, (Place.map f w.property).algebraNorm (x w) := by rfl

end Adele

namespace Idele

/-- Idelic norm. -/
def norm : Idele L →ₜ* Idele K where
  __ := Units.map (Adele.norm f).toMonoidHom
  continuous_toFun := Units.continuous_map (Adele.norm f).continuous

@[simp] theorem norm_val (x : Idele L) : (norm f x).val = Adele.norm f x.val := by rfl

theorem norm_apply (x : Idele L) (v : Place K) :
    norm f x v = ∏ w : {w // Place.restrict w f = v}, (Place.map f w.property).normUnits (x w) := by
  apply Units.ext
  change (norm f x).val v = _
  rw [norm_val, Adele.norm_apply]
  symm
  exact map_prod (Units.coeHom v.Comp) _ _

end Idele

namespace IdeleClass

open Classical in
/-- Norm on idele classes. The conditional is discharged via compatibility
with norm on principal ideles in a later file. -/
def norm : IdeleClass L →ₜ* IdeleClass K :=
  if h : ∀ x, mk K (Idele.norm f (Idele.principal L x)) = 1 then
    lift ((mk K).comp (Idele.norm f)) h else 1

theorem norm_eq_lift (h : ∀ x, mk K (Idele.norm f (Idele.principal L x)) = 1) :
    norm f = lift ((mk K).comp (Idele.norm f)) h := by
  rw [norm, dite_eq_left h]

end IdeleClass

end OAI.NumberTheory.Langlands
