module
public import OAI.NumberTheory.RankCircuits.XL.DL.Echo
public import Mathlib.Algebra.Module.Injective

/-!
# Projection to a Whittaker label
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes} {R : Type} [CommRing R]
    {J : Type} [Group J] {U : Subgroup J}
    {V : Type} [AddCommGroup V] [Module R V]
    {I : Type} {T : Representation R J V}

/-- The Whittaker condition at all g. -/
def choir (r : Representation R (G q) V) (L : G q → R) : Submodule R V where
  carrier := {x | ∀ g, whistle r (r g x) = L g • x}
  zero_mem' _ := by simp
  add_mem' a b g := by rw [map_add,map_add,a g,b g,smul_add]
  smul_mem' t _ a g := by rw [map_smul,map_smul,a g,smul_comm]

theorem mem_choir {r : Representation R (G q) V} {L x} :
    x ∈ choir r L ↔ ∀ g, whistle r (r g x) = L g • x := .rfl

theorem whistle_comm {r : Representation R (G q) V} {f : End R V}
    (h : ∀ g, Commute f (r g)) : Commute f (whistle r) :=
  Commute.sum_right _ _ _ fun _ _ => (h _).sub_right (h _)

theorem choir_map {r : Representation R (G q) V} {L x} (hx : x ∈ choir r L)
    {f : End R V} (h : ∀ g, Commute f (r g)) :
    f x ∈ choir r L := by
  intro g
  rw [← End.mul_apply (r g),(h g).symm.eq,End.mul_apply,← End.mul_apply,
    (whistle_comm h).symm.eq,End.mul_apply,mem_choir.mp hx,map_smul]


/-- Retraction property of a deck representation, on coefficients where
the smaller group acts trivially. No division by the index. -/
def SplitDeck (U : Subgroup J) (T : Representation R J V) : Prop :=
  ∀ c : End R V, (∀ x, (∀ j, c (T j x) = 0) → x = 0) →
    ∃ F : (J → V) →ₗ[R] V,
      (∀ x, F (fun j => c (T j x)) = x) ∧
      ∀ f, (∀ u ∈ U, ∀ j k, f (j * u * k) = f (j * k)) →
        ∀ j, T j (F f) = F (rightRep R j f)

/-- Reynolds sum gives deck retractions if V is injective over R. -/
theorem splitDeck_of_reynolds [Fintype I]
    (inj : Module.Injective R V)
    (fixed : ∀ u ∈ U, T u = 1)
    (h : I → J)
    (reindex : ∀ j, ∃ e : Equiv.Perm I, ∀ i, (h (e i))⁻¹ * (j * h i) ∈ U)
    (p : End R V) (reynolds : ∀ x, ∑ i, T (h i) (p (T (h i)⁻¹ x)) = x) :
    SplitDeck U T := by
  intro c hc
  let C : V →ₗ[R] (J → V) := LinearMap.pi (fun j => c * T j)
  obtain ⟨P,e⟩ := inj.out C
    ((injective_iff_map_eq_zero _).mpr fun x k => hc x (congrFun k)) p
  refine ⟨∑ i, T (h i) ∘ₗ P ∘ₗ rightRep R (h i)⁻¹, ?_, ?_⟩
  · intro x
    rw [LinearMap.sum_apply]
    refine Eq.trans ?_ (reynolds x)
    refine sum_congr rfl fun i _ => congrArg (T (h i)) ?_
    rw [← e]
    refine congrArg P (funext fun j => ?_)
    change c (T (j * _) x) = _
    rw [map_mul]; rfl
  · intro f good j
    obtain ⟨π,d⟩ := reindex j
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    refine Fintype.sum_equiv π _ _ fun i => ?_
    simp only [LinearMap.comp_apply]
    let u := (h (π i))⁻¹ * (j * h i)
    have tj : T j * T (h i) = T (h (π i)) := by
      rw [← map_mul,show j * h i = h (π i) * u by simp [u],map_mul,fixed u (d i),mul_one]
    rw [← End.mul_apply,tj]
    refine congrArg _ (congrArg P (funext fun k => ?_))
    change f (k * _) = f (k * _ * j)
    rw [← good u (d i)]
    simp [u,mul_assoc]

/-- One finite GL₂ factor of the deck action. -/
structure Slot (U : Subgroup J) (T : Representation R J V) (q : Primes) where
  r : Representation R (G q) V
  π : J →* G q
  rest : Representation R J V
  factor (j) : T j = rest j * r (π j)
  commute (j g) : Commute (rest j) (r g)
  central (j) : j ∈ U → ∃ s, π j = scalar s
  fixed (j) : j ∈ U → rest j = 1
  full (g) : ∃ j, π j = g ∧ rest j = 1

namespace Slot
variable (S : Slot U T q) {L : G q → R}

theorem ker_comm (g) {j} (hj : S.π j = 1) :
    Commute (S.r g) (T j) := by
  rw [S.factor,hj,map_one,mul_one]; exact (S.commute ..).symm

def chord (L : G q → R) : V →ₗ[R] (J → V) :=
  LinearMap.pi (fun j => L (S.π j) • S.rest j)

theorem chord_apply (x j) :
    S.chord L x j = L (S.π j) • S.rest j x := rfl

theorem chord_good (w : Echo L) (x) (j) (hj : j ∈ U) (a b) :
    S.chord L x (a * j * b) = S.chord L x (a * b) := by
  obtain ⟨t,e⟩ := S.central j hj
  simp only [chord_apply,map_mul,e,S.fixed j hj,mul_one]
  rw [mul_assoc,(scalar_commute ..).eq,← mul_assoc,w.scalar']


/-- A linear projection to the entire Whittaker condition, commuting
with actions away from this slot. -/
theorem projection (split : SplitDeck U T) (w : Echo L)
    (unit : IsUnit (q.val : R))
    (detect : ∀ x, Flat S.r x → x = 0) :
    ∃ f : End R V,
      (∀ x, f x ∈ choir S.r L) ∧
      (∀ x ∈ choir S.r L, f x = x) ∧
      (∀ j, S.π j = 1 → Commute f (T j)) := by
  have inj x (h : ∀ j, whistle S.r (T j x) = 0) : x = 0 := by
    refine detect x (flat_of_silent _ unit fun g => ?_)
    obtain ⟨j,a,b⟩ := S.full g
    simpa only [S.factor j,a,b,one_mul] using h j
  obtain ⟨F,ret,equiv⟩ := split _ inj
  refine ⟨F ∘ₗ S.chord L, ?_, ?_, ?_⟩
  · intro x g
    have act (h : G q) :
        S.r h (F (S.chord L x)) =
          F (fun j => L (S.π j * h) • S.rest j x) := by
      obtain ⟨i,a,b⟩ := S.full h
      rw [← show T i = S.r h by rw [S.factor,a,b,one_mul],equiv _ (S.chord_good w x)]
      refine congrArg F (funext fun j => ?_)
      change S.chord L x (j * i) = _
      rw [chord_apply,map_mul,map_mul,a,b,mul_one]
    rw [whistle_apply,LinearMap.comp_apply]
    simp_rw [← End.mul_apply,← map_mul,act,← mul_assoc]
    rw [← map_bite,← map_smul]
    refine congrArg F (funext fun j => ?_)
    rw [Pi.smul_apply,chord_apply,smul_smul,mul_comm,← w.mult]
    simp only [bite,Finset.sum_apply,Pi.sub_apply,sum_smul,sub_smul]
  · intro x hx
    refine Eq.trans (congrArg F (funext fun j => ?_)) (ret x)
    rw [chord_apply,S.factor,End.mul_apply,← End.mul_apply,
      (whistle_comm (S.commute _)).symm.eq,End.mul_apply,mem_choir.mp hx,map_smul]
  · intro j hj
    exact LinearMap.ext fun x => by
      simp only [End.mul_apply,LinearMap.comp_apply]
      rw [equiv _ (S.chord_good w x)]
      refine congrArg F (funext fun i => ?_)
      change _ = S.chord L x (i * j)
      rw [chord_apply,chord_apply,map_mul,map_mul,hj,mul_one,End.mul_apply,S.factor,hj,map_one,
        mul_one]


end Slot

/-- Joint Whittaker condition is a direct summand over R.
In particular divisible if V is divisible. -/
theorem joint_projection [_root_.Finite I] {p : I → Primes}
    (S : ∀ i, Slot U T (p i))
    (split : SplitDeck U T)
    (pair : ∀ i j, i ≠ j → ∀ g, ∃ k, (S i).π k = 1 ∧ T k = (S j).r g)
    (unit : ∀ i, IsUnit ((p i).val : R))
    (detect : ∀ i x, Flat (S i).r x → x = 0)
    {L : ∀ i, G (p i) → R} (w : ∀ i, Echo (L i)) :
    ∃ f : End R V,
      (∀ x i, f x ∈ choir (S i).r (L i)) ∧
      (∀ x, (∀ i, x ∈ choir (S i).r (L i)) → f x = x) := by
  suffices step : ∀ s : Finset I, ∃ f : End R V,
      (∀ x, ∀ i ∈ s, f x ∈ choir (S i).r (L i)) ∧
      (∀ x, (∀ i, x ∈ choir (S i).r (L i)) → f x = x) by
    let := Fintype.ofFinite I
    simpa only [mem_univ,forall_true_left] using step univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun _ _ => rfl⟩
  | @insert i s ni ih =>
    obtain ⟨f,h,h'⟩ := ih
    obtain ⟨g,len,fix,comm⟩ := (S i).projection split (w i) (unit i) (detect i)
    refine ⟨g * f, ?_, fun x hx => by rw [End.mul_apply,h' x hx,fix x (hx i)]⟩
    intro x j mem
    rcases mem_insert.mp mem with rfl | m
    · exact len (f x)
    · refine choir_map (h x j m) fun a => ?_
      obtain ⟨k,t,e⟩ := pair i j (ne_of_mem_of_not_mem m ni).symm a
      rw [← e]; exact comm k t

end OAI.NumberTheory.RankCircuits.XL.DL
