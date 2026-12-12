module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Registers
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.MaskCost

/-!
# Cutlery: some further results on amplification

* Slot types (below).
* Output differences (`Ladle`, near end of file).

# Auxiliary slots with growth control

Exact slot types that can be used for amplification, recovering by
stabilization the AuxiliaryCompletion for a given policy. In particular:

* Log-dimension bound on auxiliary registers, for both fires,
  uniform or along the ultrafilter.
* Archimedean: if policy is generous enough, can also take slot
  types as in C (polynomial dimension) plus radix registers of
  bounded log-dimension cost, **even for a policy going all the way
  up to the full log-dimension allowance**.

Choose also, for example, whether to take register or dimension as
indexing the types. `Settings` includes the former and even custom choices.

Growth uses `param` (inverse-square of step, or 1 if larger) for
uniform bounds of log-dimension here. All our concrete
exact step applications, this is (replicas) × (copies).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation
open Filter

variable {ι : Type}

theorem one_le_param (m : ValuedScale ι) (i : ι) : 1 ≤ param m i := le_max_left ..

def tidy (m : ValuedScale ι) : Mask (Safe m) where
  ok A := ∃ c : ℝ, ∀ i, Real.log (A.dim i) ≤ c * param m i
  unit := ⟨0, fun _ => by simp [Frame.dim]⟩
  pair {A B} := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, fun i => by
      rw [Frame.dim_prod, Real.log_mul (A.dim_pos i).ne' (B.dim_pos i).ne', add_mul]
      exact add_le_add (ha i) (hb i)⟩

def widthMask (m : ValuedScale ι) : Range → Mask (Safe m)
  | .uniform => tidy m
  | .along => Mask.rated m

section
variable {m : ValuedScale ι}

theorem rated_iff (A : Safe m) :
    (Mask.rated m).ok A ↔
    ∃ c, ∀ᶠ i in m.U, Real.log (A.dim i) ≤ c * param m i := by
  rw [Mask.rated_iff]
  refine exists_congr fun c => eventually_congr ?_
  filter_upwards [m.step_grows.eventually (eventually_ge_atTop 1)] with i hi
  rw [param, max_eq_right (one_le_pow₀ hi), inv_pow]
  exact (le_div_iff₀' (sq_pos_of_pos (m.step_pos i))).symm.trans (by rw [div_eq_mul_inv])

theorem tidy_le_rated (m : ValuedScale ι) : tidy m ≤ Mask.rated m := by
  rintro A ⟨c,h⟩
  exact (rated_iff A).mpr ⟨_,.of_forall h⟩

theorem Slow.tidy {A : Safe m} : Slow A → (tidy m).ok A := by
  rintro ⟨k,c,hc,h⟩
  refine ⟨Real.log c + k, fun i => le_trans (Real.log_le_log (A.dim_pos i) (h i)) ?_⟩
  have := one_le_param m i
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, add_mul]
  exact add_le_add (le_mul_of_one_le_right (Real.log_nonneg hc) this)
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))

theorem neat_tidy (m : ValuedScale ι) [Digit] : Mask.neat m ≤ tidy m := by
  rintro A ⟨-,c,h⟩
  refine ⟨max c 0, fun i => ?_⟩
  have h' : Real.log (A.dim i) ≤ (max c 0) / m.step i ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos (m.step_pos i))).mpr ((h i).trans (le_max_left ..))
  rw [div_eq_mul_inv, ← inv_pow] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (le_max_right ..))

/-- Polynomial and radix slots. -/
def narrow (m : ValuedScale ι) [Digit] (u : Range) (A : Safe m) : Prop :=
  poly m u A ∨ radix m u A

variable [Digit]

theorem narrow_width (u : Range) (A : Safe m) :
    narrow m u A → (widthMask m u).ok A := by
  cases u
  · exact fun h => h.elim Slow.tidy (fun g => neat_tidy _ g)
  · exact fun h => h.elim (fun g => Mask.poly_le_rated _ g)
      (fun g => Mask.radix_le_rated _ g)

theorem narrow_mask (u : Range) {S : Mask (Safe m)}
    (poly : Mask.poly m ≤ S) (radix : Mask.radix m ≤ S)
    (A : Safe m) : narrow m u A → S.ok A :=
  fun h => h.elim (fun g => poly (poly_ok _ g)) (fun g => radix (radix_ok _ g))

theorem narrow_uniform {S : Mask (Safe m)}
    (poly : Mask.poly m ≤ S) (neat : Mask.neat m ≤ S)
    (A : Safe m) : narrow m .uniform A → S.ok A :=
  fun h => h.elim (fun g => poly (Slow.allowed g)) (fun g => neat g)

end

section
variable {m : ValuedScale ι}

/-- Slot types (with assigned registers) represent all prescribed dimensions. -/
structure Listens (p : Safe m → Prop) {D : Type 1} (r : D → Safe m) : Prop where
  allowed (d : D) : p (r d)
  reads (A : Safe m) (h : p A) : ∃ d : D, (r d).dim = A.dim

lemma repertoire_listens (p : Safe m → Prop) : Listens p (repertoire p) :=
  ⟨(·.property), fun A h => ⟨⟨A,h⟩, rfl⟩⟩

lemma exists_listens_unique (p : Safe m → Prop) :
    ∃ (D : Type 1) (r : D → Safe m),
      Listens p r ∧ Function.Injective (fun d => (r d).dim) := by
  let f (x : {A // p A}) := x.val.dim
  refine ⟨ULift (Set.range f), fun d => (d.down.property.choose).val, ⟨fun d => ?_, ?_⟩, ?_⟩
  · exact d.down.property.choose.property
  · intro A h
    let e : A.dim ∈ Set.range f := ⟨⟨A,h⟩,rfl⟩
    exact ⟨⟨⟨_,e⟩⟩, e.choose_spec⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg ULift.up (Subtype.ext
      (x.property.choose_spec.symm.trans (h.trans y.property.choose_spec)))

end

section
variable [OperatorBounds] [Stabilize.{1,1}] (C : PriceSystem ι)

structure Tuned {S} (L : Nook C S) (u : Range) : Prop where
  size : L.Radius ≤ widthMask C.mood u
  axes {A : Safe C.mood} (h : Slow A) : ∃ B, L.Radius.ok B ∧ B.dim = A.dim

/-- Options for slot types on one and the same mask. -/
structure Settings (S : Mask (Safe C.mood)) (p : Safe C.mood → Prop) (u : Range) : Prop where
  full : ∃ L : Nook C S, Assigns C L (repertoire p) ∧ Tuned C L u ∧ L.Broad
  custom {D : Type 1} {r : D → Safe C.mood} (h : Listens p r) :
    ∃ L : Nook C S, Assigns C L r ∧ Tuned C L u

end

structure Cutlery : Prop where
  buffet : Buffet
  wide {ι : Type} [OperatorBounds] [Stabilize.{1,1}] (C : PriceSystem ι) (u : Range) :
    Settings C (Mask.rated C.mood) (widthMask C.mood u).ok u
  arch {ι : Type} [OperatorBounds] [Stabilize.{1,1}] [Digit]
    {b : ChargeScale ι} (s) (p) (S : Mask (Safe b.arch)) (u : Range)
    (allow : ∀ A, narrow b.arch u A → S.ok A)
    (ceiling : S ≤ Mask.rated b.arch) :
    Settings (.arch b s p) S (narrow b.arch u) u

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply

/-!
# Output differences after linear subquotient

Statements for C2, with the common dimension scale explicit.
Shares `SQ` with Packet, stating here directly in ledger
notation from the two-fire setup.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ShiftedLattice OAI.Analysis ThermalPrice
open Filter Topology

variable {ι : Type}

section
variable [OperatorBounds] {C : PriceSystem ι} {A : Safe C.mood}

/-- Output volume, at input dimension as scale. -/
def SQ.fee (Q : SQ A.toFrame) (a : Hall C A) :=
  vol (((a.val : AmbientLattice C A.bulk A.toFrame).pull Q.Mid Q.incl Q.inj).push Q.Out Q.proj Q.surj)

/-- r is the normalized difference of total volumes
of the outputs. D is the dimension scale we use here
(not necessarily the input dimension). -/
def TotalAt (Q : SQ A.toFrame) (a b : Hall C A) (D : Bulk ι) (r : ℝ) : Prop :=
  ∀ T U : ι → ℝ,
    trim C.ultra (fun i => T i / A.dim i) = Q.fee a →
    trim C.ultra (fun i => U i / A.dim i) = Q.fee b →
    Tendsto (fun i => (T i - U i) / D i) C.U (𝓝 r)

end

section
open Whole
variable [OperatorBounds] [Stabilize.{1,1}]
  (C : PriceSystem ι)
  {S : Mask (Safe C.mood)}
  (L : Nook C S) (I : L.D → Type 1)
  (A : Safe C.mood)

/-- Output-volume differences in the completed amplification,
including after further amplification of input and map by
all the tray registers in a placement.

`f` is just a potential for expressing differences, so
only determined up to additive constant. -/
structure Portion (D : Bulk ι) (Q : SQ A.toFrame)
    (f : Whole C L I A → ℝ) : Prop where
  here (a b : Hall C A) :
    TotalAt Q a b D (f (solo C L I a) - f (solo C L I b))
  tray (t : Tray L.reg I) (a b : Hall C (A ◇ t.reg)) :
    TotalAt (Q.amp t.reg.toFrame) a b (D * t.reg.bulk)
      (f (place C L t a) - f (place C L t b))
  continuous : Continuous f
  gap_control (x y) :
    f x - f y ≤ gap x y * C.ratio A.bulk D

end

/-- Differences are well-defined by approximation and controlled
by the (input-dimension weighted) gap. -/
structure Ladle : Prop where
  buffet : Buffet
  portion {ι : Type} [OperatorBounds] [Stabilize.{1,1}]
    (b : ChargeScale ι) (s : ι → Side) (p : ∀ i, Thermal (b.t i))
    {S : Mask (Safe b.arch)} (L : Nook (.arch b s p) S)
    (I : L.D → Type 1) [∀ d, Infinite (I d)]
    (A : Safe b.arch) (D : Bulk ι) (h : b.Fits A.bulk D) (Q : SQ A.toFrame) :
    ∃ f, Portion (.arch b s p) L I A D Q f

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
