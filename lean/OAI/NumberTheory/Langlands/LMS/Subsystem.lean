module

public import OAI.NumberTheory.Langlands.LMS.CompletionAPI
public import OAI.NumberTheory.Langlands.LMS.Generation
public import OAI.NumberTheory.Langlands.BTSubspaces
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# The subsystem as an LMS
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.Subsys

noncomputable section
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} (U : Subsys S) {A : Row C}

def subspace (A : Row C) : BT.Subspace (S A) where
  has := U.has
  sup := U.sup
  inf := U.inf
  shifted := U.shift

theorem complete (A : Row C) : CompleteSpace (U.subspace A).Pt :=
  (U.closed A).completeSpace_coe

theorem cat (A : Row C) : CAT0 (U.subspace A).Pt := by
  have := U.complete A
  have := BTMetric.rankCC (U.subspace A).Pt
  exact BT.cat _

def system : LMS C where
  Pt A := (U.subspace A).Pt
  zero := ⟨⟨0, U.zero _⟩⟩
  complete _ := U.complete
  cat _ := U.cat
  mass := S.mass
  rk_zero := S.rk_zero
  act e x := ⟨S.act e x.val, U.act x.property _⟩
  sum h x y := ⟨S.sum h x.val y.val, U.sum x.property y.property _⟩
  mul x y := ⟨S.mul x.val y.val, U.mul x.property y.property⟩
  act_refl x := Subtype.ext (S.act_refl x.val)
  act_trans e f x := Subtype.ext (S.act_trans e f x.val)
  act_zero e := Subtype.ext (S.act_zero e)
  act_sum e f h x y := Subtype.ext (S.act_sum e f h x.val y.val)
  act_sumAssoc h k x y z := Subtype.ext (S.act_sumAssoc h k x.val y.val z.val)
  act_sumComm h x y := Subtype.ext (S.act_sumComm h x.val y.val)
  sum_zero_zero h := Subtype.ext (S.sum_zero_zero h)
  act_mul e f x y := Subtype.ext (S.act_mul e f x.val y.val)
  act_mulAssoc x y z := Subtype.ext (S.act_mulAssoc x.val y.val z.val)
  act_mulComm x y := Subtype.ext (S.act_mulComm x.val y.val)
  act_oneMul x := Subtype.ext (S.act_oneMul x.val)
  act_mulOne x := Subtype.ext (S.act_mulOne x.val)
  act_sumMul h x y z := Subtype.ext (S.act_sumMul h x.val y.val z.val)
  act_mulSum h x y z := Subtype.ext (S.act_mulSum h x.val y.val z.val)
  mul_zero_zero a b := Subtype.ext (S.mul_zero_zero a b)
  rk_act e x := S.rk_act e x.val
  act_shift e x t := Subtype.ext (S.act_shift e x.val t)
  rk_sum h x y := S.rk_sum h x.val y.val
  sum_shift h x y t := Subtype.ext (S.sum_shift h x.val y.val t)
  sum_sup h x x' y y' := Subtype.ext (S.sum_sup h x.val x'.val y.val y'.val)
  rk_mul x y := S.rk_mul x.val y.val
  shift_mul x y t := Subtype.ext (S.shift_mul x.val y.val t)
  mul_sup_left x x' y := Subtype.ext (S.mul_sup_left x.val x'.val y.val)
  gap_shear x y := S.gap_shear x.val y.val
  act_mono e := fun x y h => S.act_mono e (a := x.val) (b := y.val) h
  sum_interval h x x' y z ha hb := by
    obtain ⟨w, hw⟩ := S.sum_interval h (x := x.val) (x' := x'.val) (y := y.val)
      (z := z.val) ha hb
    have hh := U.proj h z.property
    rw [hw, proj_sum] at hh
    exact ⟨⟨w, hh⟩, Subtype.ext hw⟩

def incl : U.system.Embedding S where
  toFun x := x.val
  dist_map _ _ := rfl
  map_zero _ := rfl
  map_act _ _ := rfl
  map_shift _ _ := rfl
  map_sum _ _ _ := rfl
  map_mul _ _ := rfl

theorem has_incl (x : U.system A) : U.has (U.incl x) := x.property

@[simp] theorem range_incl : U.incl.range = U := by
  ext A x
  rw [Embedding.range_has]
  exact ⟨by rintro ⟨y, rfl⟩; exact U.has_incl y, fun h => ⟨⟨x, h⟩, rfl⟩⟩

variable {t : Bool} {T : LMS C t}

def lift (f : T.Embedding S) (hf : ∀ ⦃A⦄ (x : T A), U.has (f x)) : T.Embedding U.system where
  toFun x := ⟨f x, hf x⟩
  dist_map x y := f.dist_map x y
  map_zero A := Subtype.ext (f.map_zero A)
  map_act e x := Subtype.ext (f.map_act e x)
  map_shift x t := Subtype.ext (f.map_shift x t)
  map_sum h x y := Subtype.ext (f.map_sum h x y)
  map_mul x y := Subtype.ext (f.map_mul x y)

@[simp] theorem incl_lift (f : T.Embedding S) (hf) (x : T A) :
    U.incl (U.lift f hf x) = f x := rfl

end
end OAI.NumberTheory.Langlands.LMS.Subsys
namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}

theorem Embedding.generates_iff {T : LMS C} (e : S.Embedding T)
    (P : ∀ {A}, S A → Prop) :
    S.Generates P ↔ T.span (fun y => ∃ x, P x ∧ e x = y) = e.range := by
  rw [← e.map_span, range, LMS.generates_iff]
  exact ⟨congrArg _, fun h => by simpa using congrArg e.comap h⟩

theorem span_generates (P : ∀ {A}, S A → Prop) :
    (S.span P).system.Generates (fun x => P ((S.span P).incl x)) := by
  rw [(S.span P).incl.generates_iff, Subsys.range_incl]
  refine le_antisymm (span_mono ?_) (span_mono ?_)
  · rintro _ _ ⟨_, h, rfl⟩; exact h
  · exact fun _ x h => ⟨⟨x, span_has h⟩, h, rfl⟩

namespace Embedding

variable {b : Bool} {T : LMS C b} (e : T.Embedding S) {A B : Row C}

theorem map_grading_of_bound (h : A.Same B) {z : T h.sum} (hz : IsScalarBound 0 z) :
    e (T.proj h z) = S.proj h (e z) ∧ e (T.rest h z) = S.rest h (e z) := by
  obtain ⟨t, hlo, hhi⟩ := hz
  rw [← T.sum_zero_zero h, ← sum_shift] at hlo hhi
  have hl := (e.map_sum ..).ge.trans (e.map_le_map.mpr hlo)
  have hh := (e.map_le_map.mpr hhi).trans (e.map_sum ..).le
  have hp := S.sup_sum_cut h hl hh
  have hr := S.inf_sum_cut h hl hh
  rw [← e.map_sum, ← e.map_sup, T.sup_sum_cut _ hlo hhi, e.map_sum, sum_inj] at hp
  rw [← e.map_sum, ← e.map_inf, T.inf_sum_cut _ hlo hhi, e.map_sum, sum_inj] at hr
  exact ⟨hp.1, hr.2⟩

open BTMetric

def closedImage : Subsys S where
  has y := y ∈ closure (Set.range e.toFun)
  zero A := subset_closure ⟨_, e.map_zero A⟩
  closed _ := isClosed_closure
  act hx i := map_mem_closure (S.continuous_act i) hx (by
    rintro _ ⟨x, rfl⟩; exact ⟨_, e.map_act i x⟩)
  shift hx t := map_mem_closure (f := (shift · t)) (isometry_shift t).continuous hx (by
    rintro _ ⟨x, rfl⟩; exact ⟨_, e.map_shift x t⟩)
  sum hx hy h := map_mem_closure₂ (S.continuous_sum h) hx hy (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, e.map_sum h x y⟩)
  mul hx hy := map_mem_closure₂ (S.continuous_mul ..) hx hy (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, e.map_mul x y⟩)
  sup hx hy := map_mem_closure₂ lipschitz_sup.continuous hx hy (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, e.map_sup x y⟩)
  inf hx hy := map_mem_closure₂ lipschitz_inf.continuous hx hy (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, e.map_inf x y⟩)
  proj h _ hz := by
    refine closure_minimal ?_ (isClosed_closure.preimage (S.continuous_proj h)) hz
    rintro _ ⟨x, rfl⟩
    refine (dense_isScalarBound 0).induction ?_
      (isClosed_closure.preimage ((S.continuous_proj h).comp (e.continuous _))) x
    exact fun _ hw => subset_closure ⟨_, (e.map_grading_of_bound h hw).1⟩
  rest h _ hz := by
    refine closure_minimal ?_ (isClosed_closure.preimage (S.continuous_rest h)) hz
    rintro _ ⟨x, rfl⟩
    refine (dense_isScalarBound 0).induction ?_
      (isClosed_closure.preimage ((S.continuous_rest h).comp (e.continuous _))) x
    exact fun _ hw => subset_closure ⟨_, (e.map_grading_of_bound h hw).2⟩

theorem closedImage_has (x : T A) : e.closedImage.has (e x) :=
  subset_closure ⟨x, rfl⟩

/-- A completion by closing the image of any embedding into a complete system. -/
noncomputable def completion : Completion T where
  space := e.closedImage.system
  emb := e.closedImage.lift e (fun _ => e.closedImage_has)
  dense A x := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have hx : x.val ∈ closure (Set.range e.toFun) := x.property
    obtain ⟨_, ⟨y, rfl⟩, hh⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨_, ⟨y, rfl⟩, hh⟩

end Embedding
end OAI.NumberTheory.Langlands.LMS
