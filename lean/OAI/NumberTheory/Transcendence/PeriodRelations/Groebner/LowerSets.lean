module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Degree
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Cones
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Decomposing lower sets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

open Cones

variable {σ : Type*}

/-- Count by total degree. -/
def hist (s : Set (σ →₀ ℕ)) : ℕ → ℕ :=
  fun d => (s ∩ {e | e.degree = d}).ncard

def orthant (a : Finset σ) : Set (σ →₀ ℕ) :=
  {e | e.support ⊆ a}

structure Decomp (s : Set (σ →₀ ℕ)) (t : Bag) : Prop where
  eq : hist s = series t
  face : ∀ c ∈ t, ∃ a, orthant a ⊆ s ∧ c.dim ≤ a.card
  width : ∀ a, orthant a ⊆ s → ∃ c ∈ t, a.card ≤ c.dim
  early : Early 0 t
  corner : ∀ {e}, Minimal (· ∉ s) e → e.degree ≤ t.card

theorem hist_orthant (a : Finset σ) :
    hist (orthant a) = Nat.multichoose a.card := by
  classical
  ext d
  have h : orthant a ∩ {e | e.degree = d} = (a.finsuppAntidiag d : Set _) := by
    ext e
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_finsuppAntidiag']
    exact and_comm
  rw [hist, h, Set.ncard_coe_finset,
    Finset.card_finsuppAntidiag_nat_eq_multichoose]

theorem hist_univ [Finite σ] :
    hist (Set.univ : Set (σ →₀ ℕ)) = Nat.multichoose (Nat.card σ) := by
  let := Fintype.ofFinite σ
  simpa [orthant, Nat.card_eq_fintype_card] using hist_orthant (σ := σ) Finset.univ

namespace Decomp

variable {s : Set (σ →₀ ℕ)} {a : Finset σ} {e : σ →₀ ℕ}

theorem empty : Decomp (∅ : Set (σ →₀ ℕ)) 0 where
  eq := by ext d; simp [hist]
  face := by simp
  width a h := (h (show (0 : σ →₀ ℕ) ∈ orthant a by simp [orthant])).elim
  early := by simp [Early]
  corner he := by
    have := Minimal.eq_of_ge he (y := 0) (by simp) (by simp)
    simp [this]

theorem ofOrthant (a : Finset σ) : Decomp (orthant a) {⟨a.card, 0⟩} where
  eq := by simp [hist_orthant, slice]
  face c hc := by
    rw [Multiset.mem_singleton] at hc
    subst c
    exact ⟨a, le_rfl, le_rfl⟩
  width b h := by
    simp
    apply Finset.card_le_card
    intro i hi
    have h' : Finsupp.single i 1 ∈ orthant b := by simp [orthant, hi]
    simpa [orthant] using h h'
  early := by simp [Early]
  corner := by
    intro e he
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp he.1

    have le : Finsupp.single i 1 ≤ e :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    rw [Minimal.eq_of_ge he (by simp [orthant, hn]) le]
    simp

theorem wf [Finite σ] :
    WellFounded (fun t s : Set (σ →₀ ℕ) => t ⊂ s ∧ IsLowerSet t) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f, h⟩
  have hf : Antitone f := antitone_nat_of_succ_le fun n => (h n).1.1
  choose x hmem hout using fun n => Set.exists_of_ssubset (h n).1
  obtain ⟨i, j, hij, hx⟩ := wqo_monomials x
  exact hout i ((h i).2 hx (hf hij (hmem j)))

def low (s : Set (σ →₀ ℕ)) (i : σ) := s ∩ {e | e i = 0}

def high (s : Set (σ →₀ ℕ)) (i : σ) := {e | e + Finsupp.single i 1 ∈ s}

variable {i : σ}

theorem high_le (hs : IsLowerSet s) : high s i ⊆ s :=
  fun _ he => hs le_self_add he

theorem step_of_ne (h : e i ≠ 0) : ∃ b, e = b + Finsupp.single i 1 := by
  obtain ⟨b, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr h))
  exact ⟨b, add_comm ..⟩

theorem split_hist [Finite σ] (s : Set (σ →₀ ℕ)) (i : σ) :
    hist s = hist (low s i) + delay 1 (hist (high s i)) := by
  ext d; cases d with
  | zero =>
    simp [hist, low, delay_apply, Finsupp.degree_eq_zero_iff]
    rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right
      (show ({0} : Set (σ →₀ ℕ)) ⊆ {e | e i = 0} by simp)]
  | succ d =>
    let u := low s i ∩ {e | e.degree = d+1}
    let v := high s i ∩ {e | e.degree = d}
    let f (e : σ →₀ ℕ) := e + Finsupp.single i 1
    have eq : s ∩ {e | e.degree = d+1} = u ∪ f '' v := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro e ⟨he, hd⟩
        by_cases hz : e i = 0
        · exact .inl ⟨⟨he, hz⟩, hd⟩
        · obtain ⟨b, rfl⟩ := step_of_ne hz
          exact .inr ⟨b, ⟨he, by simpa using hd⟩, rfl⟩

      · rintro e (he|⟨b, ⟨he, (hd : b.degree = d)⟩, rfl⟩)
        · exact ⟨he.1.1, he.2⟩
        · exact ⟨he, by simp [f, hd]⟩
    have dis : Disjoint u (f '' v) := by
      rw [Set.disjoint_left]
      rintro _ hu ⟨b, -, rfl⟩
      have : f b i = 0 := hu.1.2
      simp [f] at this
    have uf : u.Finite := (Finsupp.finite_of_degree_eq _).inter_of_right _
    have vf : v.Finite := (Finsupp.finite_of_degree_eq _).inter_of_right _
    rw [Pi.add_apply, delay_apply, ite_eq_left (by omega), Nat.add_sub_cancel,
      hist, eq, Set.ncard_union_eq dis uf (vf.image _),
      Set.ncard_image_of_injective _ (add_left_injective _)]
    rfl

theorem low_corner (he : Minimal (· ∉ s) e) (hz : e i = 0) :
    Minimal (· ∉ low s i) e :=
  ⟨fun h => he.1 h.1, fun _ hx le => he.2
    (fun h => hx ⟨h, Nat.eq_zero_of_le_zero ((le i).trans hz.le)⟩) le⟩

theorem high_corner (he : Minimal (· ∉ s) (e + Finsupp.single i 1)) :
    Minimal (· ∉ high s i) e :=
  ⟨he.1, fun _ hx le => le_of_add_le_add_right (he.2 hx (add_le_add_left le _))⟩

theorem combine [Finite σ] (hs : IsLowerSet s) {u v : Bag}
    (lo : Decomp (low s i) u) (hi : Decomp (high s i) v)
    (ha : orthant a ⊆ low s i)
    (hmax : ∀ b, orthant b ⊆ s → b.card ≤ a.card) :
    Decomp s (u + shift 1 v) := by
  obtain ⟨c, hc, hcd⟩ := lo.width a ha
  constructor
  · rw [split_hist s i, lo.eq, hi.eq, map_add, series_shift]
  · intro k hk
    rcases Multiset.mem_add.mp hk with hk|hk
    · obtain ⟨b, hb, hd⟩ := lo.face _ hk
      exact ⟨b, hb.trans Set.inter_subset_left, hd⟩
    · obtain ⟨k, hkv, rfl⟩ := mem_shift.mp hk
      obtain ⟨b, hb, hd⟩ := hi.face _ hkv
      exact ⟨b, hb.trans (high_le hs), hd⟩
  · intro b hb
    exact ⟨c, Multiset.mem_add.mpr (.inl hc), (hmax b hb).trans hcd⟩
  · intro k hk
    rw [zero_add, map_add, count_shift]
    rcases Multiset.mem_add.mp hk with hk|hk
    · exact (by simpa using lo.early k hk : k.root ≤ count k.dim u).trans le_self_add
    · obtain ⟨k, hkv, rfl⟩ := mem_shift.mp hk
      obtain ⟨b, hb, hd⟩ := hi.face k hkv

      exact Nat.add_le_add
        (count_pos.mpr ⟨c, hc, hd.trans ((hmax b (hb.trans (high_le hs))).trans hcd)⟩)
        (by simpa using hi.early k hkv)
  · intro e he
    rw [Multiset.card_add, card_shift]
    by_cases hz : e i = 0
    · exact (lo.corner (low_corner he hz)).trans le_self_add
    · obtain ⟨b, rfl⟩ := step_of_ne hz
      have : 0 < u.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hc⟩
      rw [map_add, Finsupp.degree_single, add_comm]
      exact Nat.add_le_add this (hi.corner (high_corner he))

theorem face_low (ha : orthant a ⊆ s) (hi : i ∉ a) :
    orthant a ⊆ low s i :=
  fun _ he => ⟨ha he, Decidable.byContradiction (fun h => hi (he (Finsupp.mem_support_iff.mpr h)))⟩

theorem face_insert [DecidableEq σ] (ha : orthant a ⊆ s)
    (hh : s ⊆ high s i) : orthant (insert i a) ⊆ s := by
  intro e he
  induction e using (measure (fun e => Finsupp.degree e)).wf.induction with
  | h e ih =>
    by_cases hz : e i = 0
    · apply ha
      intro j hj
      rcases Finset.mem_insert.mp (he hj) with rfl|h
      · exact (Finsupp.mem_support_iff.mp hj hz).elim
      · exact h
    · obtain ⟨b, rfl⟩ := step_of_ne hz
      apply hh
      apply ih b
      · change b.degree < Finsupp.degree _
        simp
      · exact Finset.Subset.trans (Finsupp.support_mono le_self_add) he

theorem exists_decomp [Finite σ] (hs : IsLowerSet s) :
    ∃ t, Decomp s t := by
  classical
  let := Fintype.ofFinite σ
  induction s using (wf (σ := σ)).induction with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨x, hx⟩
    · exact ⟨_, empty⟩
    have hem : orthant ∅ ⊆ s := by
      intro e he
      have : e = 0 := by simpa [orthant] using he
      subst e
      exact hs (by simp) hx
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun a => orthant a ⊆ s) Finset.card
      ⟨∅, by simpa⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax

    by_cases hsub : s ⊆ orthant a
    · rw [hsub.antisymm ha]
      exact ⟨_, ofOrthant a⟩
    obtain ⟨e, he, hen⟩ := Set.not_subset.mp hsub
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp hen
    have hl : low s i ⊂ s :=
      ⟨Set.inter_subset_left, fun h => Finsupp.mem_support_iff.mp hi (h he).2⟩
    have hh : high s i ⊂ s := by
      refine ⟨high_le hs, fun h => ?_⟩
      have := hmax _ (face_insert ha h)
      rw [Finset.card_insert_of_notMem hn] at this
      omega
    have hlo : IsLowerSet (low s i) := by
      rintro b c le ⟨hb, (hz : b i = 0)⟩
      exact ⟨hs le hb, Nat.eq_zero_of_le_zero ((le i).trans hz.le)⟩
    have hhi : IsLowerSet (high s i) := by
      intro b c le hb
      exact hs (add_le_add_left le _) hb
    obtain ⟨u, hu⟩ := ih _ ⟨hl, hlo⟩ hlo
    obtain ⟨v, hv⟩ := ih _ ⟨hh, hhi⟩ hhi
    exact ⟨_, combine hs hu hv (face_low ha hn) hmax⟩

end Decomp

variable [Finite σ] {s : Set (σ →₀ ℕ)} {K : Type*} [Field K]
variable {I : Ideal (MvPolynomial σ K)} {m : MonOrd σ}

theorem hist_valid (hs : IsLowerSet s) : Valid 0 (hist s) := by
  obtain ⟨t, h⟩ := Decomp.exists_decomp hs
  exact ⟨t, h.eq.symm, h.early⟩

theorem standard_valid (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) :
    Valid 0 (hist (standard m I)) :=
  hist_valid (standard_lower ..)

theorem corner_bound {n r : ℕ} (h : Envelope n r (hist (standard m I)))
    {e} (he : e ∈ corners m I) :
    e.degree ≤ cost n r := by
  obtain ⟨t, ht⟩ := Decomp.exists_decomp (standard_lower m I)
  rw [ht.eq] at h
  exact le_trans (ht.corner (by simpa [standard, corners] using he))
    (envelope_control h (ht.early.mono (Nat.zero_le _))).2

theorem cumulative_hist (s : Set (σ →₀ ℕ)) (d : ℕ) :
    ∑ i ∈ Finset.range (d+1), hist s i =
      (s ∩ {e | e.degree ≤ d}).ncard := by
  induction d with
  | zero => simp [hist]
  | succ d ih =>
    have h : s ∩ {e | e.degree ≤ d+1} =
        (s ∩ {e | e.degree ≤ d}) ∪ (s ∩ {e | e.degree = d+1}) := by
      rw [← Set.inter_union_distrib_left]
      congr 1
      ext
      simp
      omega

    rw [Finset.sum_range_succ, ih, hist, h, Set.ncard_union_eq _ _ _]
    · rw [Set.disjoint_left]
      simp
      omega
    · exact (Finsupp.finite_of_degree_le _).inter_of_right _
    · exact (Finsupp.finite_of_degree_eq _).inter_of_right _

theorem card_degree_le (d : ℕ) :
    ({e : σ →₀ ℕ | e.degree ≤ d} : Set _).ncard =
      (d + Nat.card σ).choose (Nat.card σ) := by
  have : hist (Set.univ : Set (σ →₀ ℕ)) = slice ⟨Nat.card σ, 0⟩ := by simp [slice, hist_univ]
  simpa [this, cumulative_slice, slice_pos] using
    (cumulative_hist (σ := σ) Set.univ d).symm

theorem graded.cumulative_hist (hm : graded m) {A : Type*} [CommRing A]
    [Algebra K A] (y : σ → A) (d : ℕ) :
    ∑ i ∈ Finset.range (d+1), hist (standard m (rel K y)) i = hilbert K y d := by
  rw [Groebner.cumulative_hist, ← (hm.isBasisLe ..).card, ← Set.ncard_coe_finset]
  congr 1
  ext; simp [and_comm]

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
