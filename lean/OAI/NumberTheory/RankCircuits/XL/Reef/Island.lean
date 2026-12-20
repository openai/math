module
import OAI.NumberTheory.RankCircuits.EC.Hasse
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import OAI.NumberTheory.RankCircuits.XL.Reef.Transport
public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val))
  (K : Type*) [Field K] [CharP K q.val]

def echo : ℤ := (q.val : ℤ) + 1 - Nat.card (Pt D)

abbrev surf (q : Nat.Primes) (K : Type*) [Field K] [CharP K q.val] :
    ZMod q.val →+* K := ZMod.castHom dvd_rfl _

abbrev island := D.map (surf q K)

lemma pow_fixed_iff (x : K) : x^q.val = x ↔ x ∈ Set.range (surf q K) := by
  constructor
  · exact fun h => (bot_le : ⊥ ≤ (surf q K).fieldRange)
      ((Subfield.mem_bot_iff_pow_eq_self _ _).mpr h)
  · rintro ⟨a,rfl⟩; rw [← map_pow, ZMod.pow_card]

namespace Island

lemma frob_ok : (island D K).map (frobenius K q.val) = island D K := by
  rw [island,D.map_map]
  exact congrArg D.map (Subsingleton.elim ..)

/-- Arithmetic Frobenius. -/
def fr : Pt (island D K) →+ Pt (island D K) :=
  Pt.map _ (frob_ok D K)

def plus : Set (Pt (island D K)) := {P | fr D K P = P}
def minus : Set (Pt (island D K)) := {P | fr D K P = -P}

variable {D K}

lemma x_fr (P : Pt (island D K)) : (fr D K P).x = P.x ^ q.val := Pt.x_map ..
lemma y_fr (P : Pt (island D K)) : (fr D K P).y = P.y ^ q.val := Pt.y_map ..
@[simp] lemma fr_eq_zero (P : Pt (island D K)) : fr D K P = 0 ↔ P = 0 := Pt.map_eq_zero ..

lemma fr_injective : Function.Injective (fr D K) := Pt.map_injective ..

variable (D K)

lemma plus_range :
    plus D K = Set.range (Pt.map (surf q K) (rfl : D.map _ = _)) := by
  ext P
  constructor
  · intro (h : fr D K P = P)
    exact Pt.exists_map _ _ ((pow_fixed_iff K _).mp (by rw [← x_fr,h]))
      ((pow_fixed_iff K _).mp (by rw [← y_fr,h]))
  · rintro ⟨P,rfl⟩
    show fr D K _ = _
    apply Pt.ext
    · exact fr_eq_zero _
    · rw [x_fr, Pt.x_map, ← map_pow, ZMod.pow_card]
    · rw [y_fr, Pt.y_map, ← map_pow, ZMod.pow_card]

lemma card_plus : (plus D K).ncard = Nat.card (Pt D) := by
  rw [plus_range]
  exact Set.ncard_range_of_injective (Pt.map_injective ..)

lemma plus_finite : (plus D K).Finite := by rw [plus_range]; exact Set.finite_range _

end Island

open Polynomial in
lemma exists_x {k : Type*} [Field k] [IsAlgClosed k] (E : WeierstrassCurve k)
    [E.IsElliptic] (x : k) : ∃ P : Pt E, P ≠ 0 ∧ P.x = x := by
  let a := E.a₁*x+E.a₃
  let b := -(x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
  let p : Polynomial k := C 1*X^2 + C a*X + C b
  have hd : p.degree = 2 := degree_quadratic one_ne_zero
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (by rw [hd]; norm_num)
  refine ⟨Pt.mk E x y ?_, Pt.mk_ne _ _ _ _, rfl⟩
  have : y^2 + (E.a₁*x+E.a₃)*y + -(x^3 + E.a₂*x^2 + E.a₄*x + E.a₆) = 0 := by
    simpa [IsRoot,p,a,b] using hy
  linear_combination this

namespace Island
open Set

private def slice : Option (ZMod q.val) → Set (Pt (island D K))
  | none => {0}
  | some a => {P | P ≠ 0 ∧ P.x = surf q K a}

private lemma unique {P : Pt (island D K)} {a b}
    (ha : P ∈ slice D K a) (hb : P ∈ slice D K b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (hb.1 ha).elim
  · exact (ha.1 hb).elim
  · exact congrArg some ((surf q K).injective (ha.2.symm.trans hb.2))

private lemma rel (P : Pt (island D K)) :
    P ∈ plus D K ∪ minus D K ↔ ∃ a, P ∈ slice D K a := by
  change fr D K P = P ∨ fr D K P = -P ↔ _
  by_cases hp : P = 0
  · subst P
    exact iff_of_true (.inl (map_zero _)) ⟨none,rfl⟩
  rw [← Pt.x_eq_iff ((fr_eq_zero _).not.mpr hp) hp, x_fr, pow_fixed_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨some a,hp,h.symm⟩, by
    rintro ⟨_|a,h⟩
    · exact (hp h).elim
    · exact ⟨a,h.2.symm⟩⟩

variable [D.IsElliptic] [IsAlgClosed K]

private lemma pair (a) : ∃ P, slice D K a = {P,-P} := by
  cases a with
  | none => exact ⟨0, by simp [slice]⟩
  | some a =>
    obtain ⟨P,hp,hx⟩ := exists_x (island D K) (surf q K a)
    refine ⟨P, Set.ext fun Q => ?_⟩
    change Q ≠ 0 ∧ Q.x = surf q K a ↔ Q = P ∨ Q = -P
    constructor
    · exact fun h => (Pt.x_eq_iff h.1 hp).mp (h.2.trans hx.symm)
    · rintro (rfl|rfl)
      · exact ⟨hp,hx⟩
      · exact ⟨neg_ne_zero.mpr hp,(Pt.x_neg _).trans hx⟩

private lemma slice_finite (a) : (slice D K a).Finite := by
  obtain ⟨_,e⟩ := pair D K a
  rw [e]; exact (finite_singleton _).insert _

private lemma double (a) :
    (plus D K ∩ slice D K a).ncard + (minus D K ∩ slice D K a).ncard = 2 := by
  have hs : slice D K a ⊆ plus D K ∪ minus D K :=
    fun _ h => (rel D K _).mpr ⟨a,h⟩
  have hf (s) : (s ∩ slice D K a).Finite := (slice_finite D K a).subset inter_subset_right
  obtain ⟨P,e⟩ := pair D K a
  by_cases hp : P = -P
  · have es : slice D K a = {P} := by rwa [← hp, pair_eq_singleton] at e
    have h : fr D K P = P ∨ fr D K P = -P := hs (by rw [es]; rfl)
    have h₁ : P ∈ plus D K := h.elim id (fun h => h.trans hp.symm)
    have h₂ : P ∈ minus D K := h.elim (fun h => h.trans hp) id
    rw [es, inter_eq_self_of_subset_right (singleton_subset_iff.mpr h₁),
      inter_eq_self_of_subset_right (singleton_subset_iff.mpr h₂), ncard_singleton]
  · have hd : Disjoint (plus D K ∩ slice D K a) (minus D K ∩ slice D K a) := by
      refine disjoint_left.mpr ?_
      rintro Q ⟨h₁,hQ⟩ ⟨h₂,-⟩
      have h : Q = -Q := Eq.trans (Eq.symm h₁) h₂
      apply hp
      rw [e] at hQ
      rcases (hQ : Q = P ∨ Q = -P) with rfl | rfl
      · exact h
      · exact (neg_neg _).symm.trans h.symm
    rw [← ncard_union_eq hd (hf _) (hf _), ← union_inter_distrib_right,
      inter_eq_self_of_subset_right hs, e, ncard_pair hp]

lemma minus_finite : (minus D K).Finite :=
  (finite_iUnion (slice_finite D K)).subset
    (fun _ h => mem_iUnion.mpr ((rel D K _).mp (.inr h)))

lemma card_total : (plus D K).ncard + (minus D K).ncard = (q.val + 1) * 2 := by
  have h (s) (hs : s ⊆ plus D K ∪ minus D K) :
      s.ncard = ∑ a, (s ∩ slice D K a).ncard := by
    calc s.ncard = (⋃ a, s ∩ slice D K a).ncard := congrArg ncard (by
          refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
          intro P hP
          obtain ⟨a,ha⟩ := (rel D K P).mp (hs hP)
          exact mem_iUnion.mpr ⟨a,hP,ha⟩)
         _ = _ := by
          rw [ncard_iUnion_of_finite (fun a => (slice_finite D K a).subset inter_subset_right),
            finsum_eq_sum_of_fintype]
          exact fun _ _ hab => disjoint_left.mpr fun _ ha hb => hab (unique D K ha.2 hb.2)
  rw [h _ subset_union_left, h _ subset_union_right, ← Finset.sum_add_distrib]
  simp [double,ZMod.card]

lemma card_minus : ((minus D K).ncard : ℤ) = (q.val : ℤ) + 1 + echo D := by
  have h := card_total D K
  rw [card_plus] at h
  unfold echo
  omega

end Island

private lemma echo_hasse_short [D.IsElliptic] [D.IsShortNF] (hq : 5 ≤ q.val) :
    (echo D)^2 ≤ 4 * (q.val : ℤ) := by
  let a : ℤ := D.a₄.cast
  let b : ℤ := D.a₆.cast
  have ha : (a : ZMod q.val) = D.a₄ := ZMod.intCast_zmod_cast _
  have hb : (b : ZMod q.val) = D.a₆ := ZMod.intCast_zmod_cast _
  have e : (EC.shortCurve a b).map (Int.castRingHom (ZMod q.val)) = D := by
    ext <;> simp [EC.shortCurve,ha,hb]
  have hp : ¬(q.val : ℤ) ∣ 4*a^3+27*b^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha,hb]
    intro h
    exact D.isUnit_Δ.ne_zero (by rw [D.Δ_of_isShortNF, h, mul_zero])
  have hne : 4*a^3+27*b^2 ≠ 0 := fun h => hp (by rw [h]; exact dvd_zero _)
  obtain ⟨_,f⟩ := EC.exists_fits hne
  have hg : f.model.Good q := ⟨hq,hp⟩
  rw [← e]
  exact hg.hasse

theorem echo_hasse [D.IsElliptic] : (echo D)^2 ≤ 4 * (q.val : ℤ) := by
  by_cases hq : 5 ≤ q.val
  · have hn (n : ℕ) (h : 0 < n) (h' : n < q.val) : (n : ZMod q.val) ≠ 0 :=
      fun he => h'.not_ge (Nat.le_of_dvd h ((CharP.cast_eq_zero_iff _ q.val n).mp he))
    let : Invertible (2 : ZMod q.val) :=
      invertibleOfNonzero (by exact_mod_cast hn 2 (by decide) (by omega))
    let : Invertible (3 : ZMod q.val) :=
      invertibleOfNonzero (by exact_mod_cast hn 3 (by decide) (by omega))
    obtain ⟨c,hc⟩ := D.exists_variableChange_isShortNF
    unfold echo
    rw [Nat.card_congr (Pt.change c rfl).toEquiv]
    exact echo_hasse_short _ hq

  let L := AlgebraicClosure (ZMod q.val)
  have hm := Island.card_minus D L
  have hpos : 0 < (Island.minus D L).ncard :=
    (Set.ncard_pos (Island.minus_finite D L)).mpr ⟨0, by show Island.fr D L 0 = -0; simp⟩
  have hp : 0 < Nat.card (Pt D) := Nat.card_pos
  have hup : echo D ≤ (q.val : ℤ) := by unfold echo; omega
  have hlo : -(q.val : ℤ) ≤ echo D := by omega
  have h4 : (q.val : ℤ) ≤ 4 := by omega
  nlinarith

end OAI.NumberTheory.RankCircuits.XL.Reef
