module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Transform

/-!
## Admissible prices, without sum condition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

@[mk_iff]
structure Admissible (v : Profile) (c : LocalIndex K) (t : ℝ) (p : PlaneTensor K → ℝ) : Prop where
  tpos : 0 < t
  nn (s) : 0 ≤ p s
  zero : p 0 = 0
  one : p 1 = 1
  mul (s r) : p (s*r) = p s * p r
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : Transform v c t L x N y d) :
    p (planeTensor N y) ≤ d * p (planeTensor L x)

abbrev LocalPrice (v : Profile) (c : LocalIndex K) (t : ℝ) := {p // Admissible v c t p}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable (P : LocalPrice v c t)

def hom : PlaneTensor K →*₀ ℝ where
  toFun := P.val
  map_one' := P.property.one
  map_mul' := P.property.mul
  map_zero' := P.property.zero

def ρ [Finite X] (L : Layout Plane X) (x : X → K) := P.hom (planeTensor L x)
def log [Finite X] (L : Layout Plane X) (x : X → K) := Real.log (P.ρ L x)

include P in
lemma tpos : 0 < t := P.property.tpos

lemma pay [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x y d} (h : Transform v c t LX x LY y d) :
    P.ρ LY y ≤ d * P.ρ LX x := P.property.pay h

@[simp] lemma unit : P.ρ ground 1 = 1 := P.property.one

lemma upper [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    P.ρ L x ≤ cost v c t L x := by simpa using P.pay (.upper v c t L x)

section

variable [Finite X] [Finite Y] (L : Layout Plane X)

lemma nn (x) : 0 ≤ P.ρ L x := P.property.nn _

@[simp] lemma zero : P.ρ L 0 = 0 := by rw [ρ, planeTensor_zero.mpr rfl, map_zero]

lemma pos {x} (hx : x ≠ 0) : 0 < P.ρ L x := by
  let : Nonempty X := (Function.ne_iff.mp hx).nonempty
  let := Fintype.ofFinite X
  obtain ⟨d,h⟩ : ∃ d, Transform v c t L x ground 1 d := Transform.all hx
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by simp) (P.pay h)) h.nn

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma mul (N : Layout Plane Y) (x y) :
    P.ρ (L.prod N) (tmul x y) = P.ρ L x * P.ρ N y :=
  P.property.mul (planeTensor L x) (planeTensor N y)

lemma log_mul (N : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod N) (tmul x y) = P.log L x + P.log N y := by
  unfold log
  rw [mul, Real.log_mul (P.pos _ hx).ne' (P.pos _ hy).ne']

lemma pow (x) (n : ℕ) : P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  rw [ρ, planeTensor_pow, map_pow]
  rfl

end

section

variable [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (L : ∀ i, Layout Plane (A i))

lemma prod (x) : P.ρ (Layout.pi L) (tpi x) = ∏ i, P.ρ (L i) (x i) := by
  rw [ρ, planeTensor_prod, map_prod]
  rfl

lemma log_prod {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [prod, Real.log_prod (fun i _ => (P.pos _ (hx i)).ne')]

end

lemma continuous_ρ [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : LocalPrice v c t => P.ρ L x) :=
  (continuous_apply _).comp continuous_subtype_val

lemma continuous_log [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : LocalPrice v c t => P.log L x) := by
  by_cases hx : x = 0
  · simp [hx,log,continuous_const]
  · exact (continuous_ρ ..).log fun P => (P.pos L hx).ne'

instance : CompactSpace (LocalPrice v c t) := by
  have hc : IsClosed {p | Admissible v c t p} := by
    simp only [admissible_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter isClosed_const (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
    all_goals
      repeat' refine isClosed_iInter fun _ => ?_
      first | apply isClosed_eq | apply isClosed_le
      all_goals fun_prop
  have h (s : PlaneTensor K) : ∃ C, ∀ p, Admissible v c t p → p s ≤ C := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => (show LocalPrice v c t from ⟨p,hp⟩).upper L x⟩
  choose C hC using h
  exact isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset hc
    (show _ ⊆ Set.Icc 0 C from fun p hp => ⟨hp.nn, fun s => hC s p hp⟩))

def shift (h : Stable v) (z : Plane) : LocalPrice v c t :=
  let f := Obj.map (K := K) (z + ·)
  ⟨P.val ∘ f, {
    tpos := P.tpos
    nn := fun _ => P.property.nn _
    zero := by rw [Function.comp_apply, map_zero, P.property.zero]
    one := by rw [Function.comp_apply, map_one, P.property.one]
    mul := by intro s r; simp only [Function.comp_apply,map_mul,P.property.mul]
    pay := fun D => P.pay (D.translate h z)
  }⟩

lemma shift_ρ [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).ρ L x = P.ρ (L.map (z + ·)) x := rfl

lemma shift_log [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).log L x = P.log (L.map (z + ·)) x := rfl

lemma shift_zero (h : Stable v) : P.shift h 0 = P := by
  apply Subtype.ext
  funext s
  exact congrArg P.val (show Obj.map (0 + ·) s = s by simp only [zero_add]; exact Obj.map_id s)

lemma shift_add (h : Stable v) (z y : Plane) :
    P.shift h (z + y) = (P.shift h y).shift h z := by
  apply Subtype.ext
  funext s
  refine congrArg P.val (show Obj.map (z + y + ·) s = Obj.map (y + ·) (Obj.map (z + ·) s)
    from ?_)
  rw [Obj.map_map, add_comm z y]
  simp [add_assoc,Function.comp_def]

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
