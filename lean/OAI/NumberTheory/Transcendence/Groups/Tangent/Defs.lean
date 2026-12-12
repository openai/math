module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Regular
public import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Zariski tangent spaces over ℂ and differentiation

On a preaffine space `X`, `ZTangent x` is the complex vector space of derivations
at a point on the coordinate ring. The ordinary calculus rules are provided
on *unbundled* regular functions (`D.eval f`, by convention zero if not regular).

For a regular map we provide the linear map on tangent spaces `dmap`, and a
version `dmapTo` with codomain transported to a specified target point.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Module

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]

/-- Zariski tangent space, inside the dual to the coordinate ring. -/
def zsTan (x : X) : Submodule ℂ (Dual ℂ (coords X)) where
  carrier := {D | ∀ f g, D (f * g) = D f * g.val x + f.val x * D g}
  zero_mem' _ _ := by simp
  add_mem' {_ _} h₁ h₂ f g := by
    simp only [LinearMap.add_apply, h₁ f g, h₂ f g, add_mul, mul_add]
    exact add_add_add_comm _ _ _ _
  smul_mem' a _ h f g := by
    rw [LinearMap.smul_apply, h, smul_add,
      ← smul_mul_assoc, ← mul_smul_comm]
    rfl

/-- The Zariski tangent space (derivations to scalars). -/
def ZTangent (x : X) : Type := zsTan x

namespace ZTangent

variable {x : X}

instance : AddCommGroup (ZTangent x) := inferInstanceAs (AddCommGroup (zsTan x))
instance : Module ℂ (ZTangent x) := inferInstanceAs (Module ℂ (zsTan x))

/-- Constructor from a functional. -/
def mk (d : Dual ℂ (coords X)) (h : ∀ f g, d (f * g) = d f * g.val x + f.val x * d g) :
    ZTangent x := ⟨d, h⟩

/-- As a functional on the coordinates. -/
def toDual : ZTangent x →ₗ[ℂ] Dual ℂ (coords X) := (zsTan x).subtype

theorem toDual_injective : Function.Injective (toDual (x := x)) :=
  (zsTan x).subtype_injective

open Classical in
/-- Differentiation of a regular function in the given tangent direction; junk on
non-regular functions. -/
def eval (D : ZTangent x) (f : X → ℂ) : ℂ :=
  if h : f ∈ coords X then toDual D ⟨f, h⟩ else 0

theorem eval_eq (D : ZTangent x) {f : X → ℂ} (h : f ∈ coords X) :
    D.eval f = toDual D ⟨f, h⟩ :=
  dite_eq_left h

theorem eval_of_notMem (D : ZTangent x) {f : X → ℂ} (h : f ∉ coords X) :
    D.eval f = 0 :=
  dite_eq_right h

theorem toDual_apply (D : ZTangent x) (f : coords X) :
    toDual D f = D.eval f.val := (D.eval_eq f.prop).symm

theorem eval_mk (d : Dual ℂ (coords X)) (h) {f : X → ℂ} (hf : f ∈ coords X) :
    (mk (x := x) d h).eval f = d ⟨f, hf⟩ :=
  eval_eq _ hf

def evalLinear (f : X → ℂ) : Dual ℂ (ZTangent x) where
  toFun D := D.eval f
  map_add' := by by_cases h : f ∈ coords X <;> simp [eval, h]
  map_smul' := by simp [eval]

theorem evalLinear_apply (f : X → ℂ) (D : ZTangent x) :
    evalLinear f D = D.eval f := rfl

@[simp]
theorem zero_eval (f : X → ℂ) : (0 : ZTangent x).eval f = 0 := map_zero (evalLinear f (x := x))

@[simp]
theorem add_eval (D D' : ZTangent x) (f : X → ℂ) : (D + D').eval f = D.eval f + D'.eval f :=
  map_add (evalLinear f) _ _

@[simp]
theorem neg_eval (D : ZTangent x) (f : X → ℂ) : (-D).eval f = - D.eval f :=
  map_neg (evalLinear f) _

@[simp]
theorem sub_eval (D D' : ZTangent x) (f : X → ℂ) : (D - D').eval f = D.eval f - D'.eval f :=
  map_sub (evalLinear f) _ _

@[simp]
theorem smul_eval (a : ℂ) (D : ZTangent x) (f : X → ℂ) : (a • D).eval f = a * D.eval f :=
  map_smul (evalLinear f) _ _

theorem sum_eval {ι : Type*} (s : Finset ι) (d : ι → ZTangent x) (f : X → ℂ) :
    (∑ i ∈ s, d i).eval f = ∑ i ∈ s, (d i).eval f :=
  map_sum (evalLinear f) _ _

theorem toDual_mul (D : ZTangent x) (f g : coords X) :
    toDual D (f * g) = toDual D f * g.val x + f.val x * toDual D g :=
  D.2 f g

theorem toDual_one (D : ZTangent x) : toDual D 1 = 0 := by
  simpa only [one_mul, OneMemClass.coe_one, Pi.one_apply, mul_one, left_eq_add] using
    toDual_mul D 1 1

theorem toDual_algebraMap (D : ZTangent x) (a : ℂ) :
    toDual D (algebraMap ℂ (coords X) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, toDual_one, smul_zero]

@[simp]
theorem eval_const (D : ZTangent x) (a : ℂ) : D.eval (fun _ => a) = 0 := by
  have h := toDual_algebraMap D a
  rw [toDual_apply] at h
  exact h

@[ext]
theorem ext {D D' : ZTangent x} (h : ∀ f, Regular f → D.eval f = D'.eval f) : D = D' := by
  apply toDual_injective
  exact LinearMap.ext fun f => by
    rw [toDual_apply, toDual_apply]
    exact h _ (regular_iff.mpr f.prop)

variable (D : ZTangent x) {f g : X → ℂ}

theorem eval_congr (h : ∀ y, f y = g y) : D.eval f = D.eval g :=
  congrArg _ (funext h)

theorem eval_add (hf : Regular f) (hg : Regular g) :
    D.eval (fun y => f y + g y) = D.eval f + D.eval g := by
  have h := map_add (toDual D) hf.coord hg.coord
  simp only [toDual_apply] at h
  exact h

theorem eval_sub (hf : Regular f) (hg : Regular g) :
    D.eval (fun y => f y - g y) = D.eval f - D.eval g := by
  have h := map_sub (toDual D) hf.coord hg.coord
  simp only [toDual_apply] at h
  exact h

theorem eval_mul (hf : Regular f) (hg : Regular g) :
    D.eval (fun y => f y * g y) = D.eval f * g x + f x * D.eval g := by
  have h := D.toDual_mul hf.coord hg.coord
  simp only [toDual_apply] at h
  exact h

@[simp]
theorem eval_const_mul (c : ℂ) (f : X → ℂ) :
    D.eval (fun y => c * f y) = c * D.eval f := by
  by_cases h : f ∈ coords X
  · have he := map_smul (toDual D) c ⟨f, h⟩
    simp only [toDual_apply] at he
    exact he
  · by_cases hc : c = 0
    · simp [hc]
    rw [D.eval_of_notMem h, mul_zero]
    apply D.eval_of_notMem
    intro hh
    exact h (inv_smul_smul₀ hc f ▸ (coords X).smul_mem (show c • f ∈ coords X from hh) c⁻¹)

@[simp]
theorem eval_mul_const (f : X → ℂ) (c : ℂ) :
    D.eval (fun y => f y * c) = D.eval f * c := by
  rw [mul_comm, ← eval_const_mul]
  exact D.eval_congr fun _ => mul_comm ..

@[simp]
theorem eval_neg (f : X → ℂ) :
    D.eval (fun y => -f y) = -D.eval f := by
  simpa only [neg_one_mul] using D.eval_const_mul (-1) f

theorem eval_sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, Regular (f i)) :
    D.eval (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, D.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    rw [D.eval_add hf.1 (regular_finsetSum _ hf.2), ih hf.2]

/-- The regular functions on which two tangents agree form a subalgebra. -/
def agree (D D' : ZTangent x) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | f ∈ coords X ∧ D.eval f = D'.eval f}
  add_mem' {f g} hf hg := by
    refine ⟨(coords X).add_mem hf.1 hg.1, ?_⟩
    have h₁ := regular_iff.mpr hf.1
    have h₂ := regular_iff.mpr hg.1
    exact (D.eval_add h₁ h₂).trans ((congrArg₂ _ hf.2 hg.2).trans (D'.eval_add h₁ h₂).symm)
  mul_mem' {f g} hf hg := by
    refine ⟨(coords X).mul_mem hf.1 hg.1, ?_⟩
    have h₁ := regular_iff.mpr hf.1
    have h₂ := regular_iff.mpr hg.1
    change D.eval (fun y => f y * g y) = D'.eval (fun y => f y * g y)
    rw [eval_mul _ h₁ h₂, eval_mul _ h₁ h₂, hf.2, hg.2]
  algebraMap_mem' a :=
    ⟨(coords X).algebraMap_mem _, (D.eval_const a).trans (D'.eval_const a).symm⟩

variable {D} {D' : ZTangent x}

theorem eq_of_agree (h : coords X ≤ agree D D') : D = D' :=
  ext fun _ hf => (h hf.mem_coords).2

theorem ext_generators {s : Set (X → ℂ)} (hs : Algebra.adjoin ℂ s = coords X)
    (h : ∀ f ∈ s, D.eval f = D'.eval f) :
    D = D' := by
  apply eq_of_agree
  rw [← hs]
  apply Algebra.adjoin_le
  intro f hf
  exact ⟨hs ▸ Algebra.subset_adjoin hf, h f hf⟩

instance [Affine X] : FiniteDimensional ℂ (ZTangent x) := by
  obtain ⟨s, hs⟩ := Affine.fg X
  let L : ZTangent x →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun f => evalLinear f.val
  exact FiniteDimensional.of_injective L fun _ _ he =>
    ext_generators hs (fun f hf => congrFun he ⟨f, hf⟩)

end ZTangent

namespace Regular

variable {x : X} {y : Y} {z : Z} {f : X → Y} {g : Y → Z}

open ZTangent

/-- Tangent map at a point, landing in the tangent space at a specified point. -/
def dmapTo (hf : Regular f) (h : f x = y) : ZTangent x →ₗ[ℂ] ZTangent y where
  toFun D := ZTangent.mk ((toDual D).comp hf.pull.toLinearMap) (fun a b => by
    subst y
    change toDual D (hf.pull _) = _
    rw [map_mul]
    exact D.toDual_mul _ _)
  map_add' _ _ := toDual_injective <| LinearMap.ext fun _ => rfl
  map_smul' _ _ := toDual_injective <| LinearMap.ext fun _ => rfl

theorem dmapTo_toDual (hf : Regular f) (h : f x = y) (D : ZTangent x) (a : coords Y) :
    toDual (hf.dmapTo h D) a = toDual D (hf.pull a) := rfl

theorem dmapTo_eval (hf : Regular f) (h : f x = y) (D : ZTangent x)
    {a : Y → ℂ} (ha : Regular a) :
    (hf.dmapTo h D).eval a = D.eval (fun u => a (f u)) := by
  rw [eval_eq _ ha.mem_coords, dmapTo_toDual]
  exact D.toDual_apply _

/-- Tangent map at a point. -/
abbrev dmap (hf : Regular f) (x : X) : ZTangent x →ₗ[ℂ] ZTangent (f x) :=
  hf.dmapTo rfl

theorem dmapTo_comp (hf : Regular f) (hg : Regular g) (h : f x = y) (h' : g y = z) :
    (hg.dmapTo h').comp (hf.dmapTo h) =
      (hg.comp' hf).dmapTo ((congrArg g h).trans h') := rfl

theorem dmapTo_dmapTo (hf : Regular f) (hg : Regular g) (h : f x = y) (h' : g y = z)
    (D : ZTangent x) :
    hg.dmapTo h' (hf.dmapTo h D) =
      (hg.comp' hf).dmapTo ((congrArg g h).trans h') D := rfl

theorem dmapTo_congr {f' : X → Y} (hf : Regular f) (hf' : Regular f') (h : f x = y)
    (h' : f' x = y) (H : ∀ u, f u = f' u) :
    hf.dmapTo h = hf'.dmapTo h' := by
  obtain rfl := funext H
  rfl

theorem dmapTo_of_id {f : X → X} (hf : Regular f) (H : ∀ u, f u = u) :
    hf.dmapTo (H x) = LinearMap.id := by
  obtain rfl := funext H
  rfl

theorem dmapTo_of_const (hf : Regular f) (H : ∀ u, f u = y) :
    hf.dmapTo (H x) = 0 := by
  obtain rfl := funext H
  ext D a ha
  simp only [dmapTo_eval, ha, eval_const, LinearMap.zero_apply, zero_eval]

theorem dmapTo_leftInverse {g : Y → X} (hf : Regular f) (hg : Regular g)
    (h : f x = y) (h' : g y = x) (H : Function.LeftInverse g f) :
    Function.LeftInverse (hg.dmapTo h') (hf.dmapTo h) := by
  intro D
  rw [dmapTo_dmapTo, (hg.comp' hf).dmapTo_of_id H]
  rfl

theorem dmapTo_injective (hf : Regular f) (h : f x = y) (hs : Function.Surjective hf.pull) :
    Function.Injective (hf.dmapTo h) := by
  intro D D' he
  apply toDual_injective
  apply LinearMap.ext
  intro a
  obtain ⟨a, rfl⟩ := hs a
  exact congrArg (fun v : ZTangent y => toDual v a) he

theorem mem_range_dmapTo_iff (hf : Regular f) (h : f x = y) (hs : Function.Surjective hf.pull)
    {D : ZTangent y} :
    D ∈ (hf.dmapTo h).range ↔
      ∀ a, Regular a → (∀ u, a (f u) = 0) → D.eval a = 0 := by
  subst y
  constructor
  · rintro ⟨D, rfl⟩ a ha h0
    rw [dmapTo_eval _ _ _ ha, D.eval_congr h0, eval_const]
  · intro h
    have h' : toDual D ∈ hf.pull.toLinearMap.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro a ha
      rw [ZTangent.toDual_apply]
      exact h _ (regular_iff.mpr a.prop) fun u =>
        congrArg (fun b : coords X => b.val u) (show hf.pull a = 0 from ha)
    obtain ⟨d, hd⟩ := h'
    refine ⟨ZTangent.mk d ?_, toDual_injective hd⟩
    intro a b
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    have he c : d (hf.pull c) = toDual D c := DFunLike.congr_fun hd c
    rw [← map_mul, he, he, he]
    exact D.toDual_mul a b

end Regular

namespace ZTangent
open scoped DualNumber
open TrivSqZeroExt

variable {x : X}

/-- Tangent vector as dual-number valued point. -/
def jet (D : ZTangent x) : coords X →ₐ[ℂ] ℂ[ε] where
  toFun a := ⟨a.val x, toDual D a⟩
  map_one' := TrivSqZeroExt.ext rfl D.toDual_one
  map_zero' := TrivSqZeroExt.ext rfl (map_zero _)
  map_add' _ _ := TrivSqZeroExt.ext rfl (map_add _ _ _)
  map_mul' a b := TrivSqZeroExt.ext rfl ((D.toDual_mul a b).trans (add_comm ..))
  commutes' c := TrivSqZeroExt.ext rfl (D.toDual_algebraMap c)

theorem jet_fst (D : ZTangent x) :
    (fstHom ℂ ℂ ℂ).comp D.jet = point x := rfl

theorem fst_jet (D : ZTangent x) (a : coords X) :
    (D.jet a).fst = a.val x := rfl

theorem snd_jet (D : ZTangent x) (a : coords X) :
    (D.jet a).snd = toDual D a := rfl

theorem jet_injective : Function.Injective (jet (x := x)) :=
  fun _ _ h => toDual_injective <| LinearMap.ext fun a =>
    congrArg snd (DFunLike.congr_fun h a)

theorem exists_jet_eq (p : coords X →ₐ[ℂ] ℂ[ε]) (h : (fstHom ℂ ℂ ℂ).comp p = point x) :
    ∃ D : ZTangent x, D.jet = p := by
  have he (a : coords X) : (p a).fst = a.val x := DFunLike.congr_fun h a
  refine ⟨mk ((sndHom ℂ ℂ).comp p.toLinearMap) ?_, AlgHom.ext fun a =>
    TrivSqZeroExt.ext (he a).symm rfl⟩
  intro a b
  change (p _).snd = (p a).snd * _ + _ * (p b).snd
  rw [map_mul, DualNumber.snd_mul, he, he, add_comm]

theorem jet_dmapTo {f : X → Y} (hf : Regular f) {y : Y} (h : f x = y) (D : ZTangent x) :
    (hf.dmapTo h D).jet = D.jet.comp hf.pull := by subst y; rfl

end ZTangent

/-! ## Products -/

namespace ZTangent

variable {x : X} {y : Y}

theorem map_le_agree {D D' : ZTangent x} {f : X → Y} (hf : Regular f)
    (h : hf.dmap x D = hf.dmap x D') :
    (coords Y).map (functionPull f) ≤ agree D D' := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨hf ha, ?_⟩
  have he := congrArg (fun v : ZTangent (f x) => toDual v ⟨a, ha⟩) h
  rw [Regular.dmapTo_toDual, Regular.dmapTo_toDual, toDual_apply, toDual_apply] at he
  exact he

theorem ext_prod {p : X × Y} {D D' : ZTangent p}
    (h : regular_fst.dmap p D = regular_fst.dmap p D')
    (k : regular_snd.dmap p D = regular_snd.dmap p D') : D = D' :=
  eq_of_agree (sup_le (map_le_agree _ h) (map_le_agree _ k))

theorem ext_pi {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    {p : ∀ i, A i} {D D' : ZTangent p}
    (h : ∀ i, (regular_apply i).dmap p D = (regular_apply i).dmap p D') : D = D' :=
  eq_of_agree (iSup_le fun i => map_le_agree _ (h i))

theorem ext_complex {p : ℂ} {D D' : ZTangent p} (h : D.eval id = D'.eval id) :
    D = D' :=
  ext_generators (s := {id}) rfl (by rintro _ rfl; exact h)

/-- Pair of tangent vectors. -/
def prod (D : ZTangent x) (E : ZTangent y) : ZTangent (x, y) :=
  (regular_id'.prodMk regular_const).dmap x D + (regular_const.prodMk regular_id').dmap y E

theorem eval_prod (D : ZTangent x) (E : ZTangent y) {f : X × Y → ℂ} (hf : Regular f) :
    (D.prod E).eval f = D.eval (fun u => f (u, y)) + E.eval (fun v => f (x, v)) := by
  rw [prod, add_eval, Regular.dmapTo_eval _ _ _ hf, Regular.dmapTo_eval _ _ _ hf]

@[simp]
theorem fst_prod (D : ZTangent x) (E : ZTangent y) :
    regular_fst.dmap _ (D.prod E) = D := by
  ext f hf
  rw [Regular.dmapTo_eval _ _ _ hf, eval_prod _ _ (hf.comp' regular_fst)]
  simp

@[simp]
theorem snd_prod (D : ZTangent x) (E : ZTangent y) :
    regular_snd.dmap _ (D.prod E) = E := by
  ext f hf
  rw [Regular.dmapTo_eval _ _ _ hf, eval_prod _ _ (hf.comp' regular_snd)]
  simp

theorem prod_fst_snd {p : X × Y} (D : ZTangent p) :
    (regular_fst.dmap p D).prod (regular_snd.dmap p D) = D :=
  ext_prod (fst_prod ..) (snd_prod ..)

def prodEquiv (p : X × Y) : ZTangent p ≃ₗ[ℂ] ZTangent p.1 × ZTangent p.2 where
  __ := (regular_fst.dmap p).prod (regular_snd.dmap p)
  invFun v := v.1.prod v.2
  left_inv := prod_fst_snd
  right_inv _ := Prod.ext (fst_prod ..) (snd_prod ..)

end ZTangent

namespace Regular
open ZTangent

variable {x : X} {y : Y} {z : Z}

theorem dmapTo_pair {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g)
    (h : f x = y) (k : g x = z) (D : ZTangent x) :
    (hf.prodMk hg).dmapTo (congrArg₂ Prod.mk h k) D = (hf.dmapTo h D).prod (hg.dmapTo k D) := by
  subst y z
  apply ext_prod
  · rw [fst_prod, dmapTo_dmapTo]
  · rw [snd_prod, dmapTo_dmapTo]

theorem dmapTo_prod {f : X × Y → Z} (hf : Regular f) (h : f (x, y) = z)
    (D : ZTangent x) (E : ZTangent y) :
    hf.dmapTo h (D.prod E) =
      (hf.comp' (regular_id'.prodMk (regular_const (y := y)))).dmapTo h D +
      (hf.comp' ((regular_const (y := x)).prodMk regular_id')).dmapTo h E := by
  rw [prod, map_add]
  rfl

end Regular

namespace ZInducing
variable {x : X} {y : Y} {f : X → Y}

theorem dmapTo_injective (hf : ZInducing f) (h : f x = y) :
    Function.Injective (hf.regular.dmapTo h) :=
  Regular.dmapTo_injective _ _ hf.surjective_pull

theorem mem_range_dmapTo_iff (hf : ZInducing f) (h : f x = y) {D : ZTangent y} :
    D ∈ (hf.regular.dmapTo h).range ↔
      ∀ a, Regular a → (∀ u, a (f u) = 0) → D.eval a = 0 :=
  Regular.mem_range_dmapTo_iff _ _ hf.surjective_pull

end ZInducing

end OAI.NumberTheory.Transcendence.Groups
