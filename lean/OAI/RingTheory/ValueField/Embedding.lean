module

public import OAI.RingTheory.ValueField.Ultrapower
public import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Data.Finset.Preimage
import Mathlib.Order.Zorn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Embedding countable ordered groups in the common value field

First, countable interval constraints have a simultaneous solution when
finitely solvable, by diagonalization along the ultrafilter. This allows
embedding a countable ordered abelian group, also relative to any given such
embedding of a subgroup.
-/

open Filter

namespace OAI.RingTheory.ValueField

private theorem finite_between {I J : Type*} (L : Finset I) (U : Finset J)
    (f : I → ℝ) (g : J → ℝ) (h : ∀ i ∈ L, ∀ j ∈ U, f i < g j) :
    ∃ x, (∀ i ∈ L, f i < x) ∧ (∀ j ∈ U, x < g j) := by
  rcases L.eq_empty_or_nonempty with rfl | hl
  · rcases U.eq_empty_or_nonempty with rfl | hu
    · exact ⟨0, by simp⟩
    obtain ⟨j, _, hj⟩ := U.exists_min_image g hu
    obtain ⟨x, hx⟩ := exists_lt (g j)
    exact ⟨x, by simp, fun _ h => hx.trans_le (hj _ h)⟩
  obtain ⟨i, hi, hi'⟩ := L.exists_max_image f hl
  rcases U.eq_empty_or_nonempty with rfl | hu
  · obtain ⟨x, hx⟩ := exists_gt (f i)
    exact ⟨x, fun _ h => (hi' _ h).trans_lt hx, by simp⟩
  obtain ⟨j, hj, hj'⟩ := U.exists_min_image g hu
  obtain ⟨x, h₁, h₂⟩ := exists_between (h i hi j hj)
  exact ⟨x, fun _ h => (hi' _ h).trans_lt h₁, fun _ h => h₂.trans_le (hj' _ h)⟩

/-- Countable interval saturation of `ValueField`. -/
public theorem realizes_countable_cut (L U : Set ValueField) (hl : L.Countable) (hu : U.Countable)
    (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ x : ValueField, (∀ l ∈ L, l < x) ∧ (∀ u ∈ U, x < u) := by
  classical
  have := hl.to_subtype
  have := hu.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat L
  obtain ⟨d, hd⟩ := Countable.exists_injective_nat U
  let A (m : ℕ) := (Finset.range m).preimage e he.injOn
  let B (m : ℕ) := (Finset.range m).preimage d hd.injOn
  choose r hr using ofSeq_surjective
  let P n m := ∀ i ∈ A m, ∀ j ∈ B m, r i n < r j n
  let k n := Nat.findGreatest (P n) n
  have hk (n) : P n (k n) :=
    Nat.findGreatest_spec (Nat.zero_le _) (by simp [P, A])
  have hke (m : ℕ) : ∀ᶠ n in hyperfilter ℕ, m ≤ k n := by
    have hp : ∀ᶠ n in hyperfilter ℕ, P n m := by
      simp only [P, eventually_all_finset, ← ofSeq_lt, hr]
      exact fun i _ j _ => h _ i.property _ j.property
    have hn : ∀ᶠ n in hyperfilter ℕ, m ≤ n :=
      (eventually_ge_atTop m).filter_mono
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    filter_upwards [hp, hn] with n hp hn
    exact Nat.le_findGreatest hn hp
  choose x hx using fun n =>
    finite_between (A (k n)) (B (k n)) (fun i => r i n) (fun j => r j n) (hk n)
  refine ⟨ofSeq x, ?_, ?_⟩
  · intro l hl
    rw [← hr l, ofSeq_lt]
    filter_upwards [hke (e ⟨l, hl⟩ + 1)] with n hn
    exact (hx n).1 ⟨l, hl⟩ (by rw [Finset.mem_preimage, Finset.mem_range]; exact hn)
  · intro u hu
    rw [← hr u, ofSeq_lt]
    filter_upwards [hke (d ⟨u, hu⟩ + 1)] with n hn
    exact (hx n).2 ⟨u, hu⟩ (by rw [Finset.mem_preimage, Finset.mem_range]; exact hn)

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- Graph condition on a partial embedding. -/
private def OrderedGraph (S : AddSubgroup (G × ValueField)) : Prop :=
  ∀ p ∈ S, 0 < p.1 ↔ 0 < p.2

variable {S : AddSubgroup (G × ValueField)}

private theorem exists_maximal (h : OrderedGraph S) :
    ∃ T, S ≤ T ∧ Maximal OrderedGraph T := by
  refine zorn_le_nonempty₀ {S | OrderedGraph S} ?_ S h
  intro c hc hd S hS
  have : Nonempty c := ⟨⟨S, hS⟩⟩
  refine ⟨iSup (fun S : c => S.val), ?_, fun S h => le_iSup (fun S : c => S.val) ⟨S, h⟩⟩
  intro p hp
  obtain ⟨T, hp⟩ :=
    (AddSubgroup.mem_iSup_of_directed hd.directedOn.directed_val).mp hp
  exact hc T.property p hp

private theorem mem_of_can_adjoin (h : Maximal OrderedGraph S) (q : G × ValueField)
    (hq : ∀ p ∈ S, ∀ n : ℤ,
      0 < p.1 + n • q.1 ↔ 0 < p.2 + n • q.2) :
    q ∈ S := by
  suffices h' : OrderedGraph (S ⊔ AddSubgroup.closure {q}) by
    exact h.2 h' le_sup_left
      ((le_sup_right (a := S)) (AddSubgroup.subset_closure (by simp)))
  intro t ht
  obtain ⟨p, hp, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp ht
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_closure_singleton.mp hz
  exact hq p hp n

variable [IsOrderedAddMonoid G]

private theorem OrderedGraph.lt_iff (h : OrderedGraph S) {p q : G × ValueField} (hp : p ∈ S) (hq : q ∈ S) :
    p.1 < q.1 ↔ p.2 < q.2 := by
  rw [← sub_pos, ← sub_pos (a := q.2)]
  exact h _ (S.sub_mem hq hp)

private theorem OrderedGraph.unique (h : OrderedGraph S) {p q : G × ValueField} (hp : p ∈ S) (hq : q ∈ S)
    (he : p.1 = q.1) : p.2 = q.2 := by
  rw [le_antisymm_iff, ← not_lt, ← h.lt_iff hq hp,
    ← not_lt (a := p.2), ← h.lt_iff hp hq, he]
  simp

private theorem mem_of_multiple (h : Maximal OrderedGraph S) {q : G × ValueField}
    {n : ℤ} (hn : 0 < n) (hq : n • q ∈ S) :
    q ∈ S := by
  apply mem_of_can_adjoin h
  intro p hp m
  have ht : n • (p + m • q) ∈ S := by
    rw [smul_add, smul_comm]
    exact S.add_mem (S.zsmul_mem hp n) (S.zsmul_mem hq m)
  simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_pos_iff_of_pos_left hn] using h.1 _ ht

variable [Countable G]

private theorem total (h : Maximal OrderedGraph S) (x : G) : ∃ y, (x, y) ∈ S := by
  -- Exact constraint, if any, already realizes x by saturation.
  by_cases hex : ∃ (p : G × ValueField), p ∈ S ∧ ∃ n : ℤ, 0 < n ∧ p.1 = n • x
  · obtain ⟨⟨a, b⟩, hp, n, hn, rfl⟩ := hex
    refine ⟨b / n, mem_of_multiple h hn ?_⟩
    have he : n • (x, b / (n : ValueField)) = (n • x, b) := by
      exact Prod.ext rfl (by
        change n • (b / (n : ValueField)) = b
        rw [zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')])
    rwa [he]
  push Not at hex
  have : Countable S :=
    Function.Injective.countable (f := fun p : S => p.val.1)
      fun p q he => Subtype.ext (Prod.ext he (h.1.unique p.property q.property he))
  -- Rational constraints p.1/n < x or x < p.1/n transport to bounds in ValueField.
  let val : S × ℤ → ValueField := fun (p, n) => p.val.2 / n
  let L := val '' {t | 0 < t.2 ∧ t.1.val.1 < t.2 • x}
  let U := val '' {t | 0 < t.2 ∧ t.2 • x < t.1.val.1}
  have hLU : ∀ l ∈ L, ∀ u ∈ U, l < u := by
    rintro _ ⟨⟨p, m⟩, ⟨hm, hp⟩, rfl⟩ _ ⟨⟨q, n⟩, ⟨hn, hq⟩, rfl⟩
    change 0 < m at hm
    change 0 < n at hn
    have hc : n • p.val.1 < m • q.val.1 := calc
      _ < n • m • x := zsmul_lt_zsmul_right hn hp
      _ = m • n • x := smul_comm ..
      _ < _ := zsmul_lt_zsmul_right hm hq
    have hc' : n • p.val.2 < m • q.val.2 :=
      (h.1.lt_iff (S.zsmul_mem p.property n) (S.zsmul_mem q.property m)).mp hc
    change p.val.2 / m < q.val.2 / n
    rw [div_lt_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)]
    simpa only [zsmul_eq_mul, mul_comm] using hc'
  obtain ⟨y, hyL, hyU⟩ := realizes_countable_cut L U
    ((Set.to_countable _).image _) ((Set.to_countable _).image _) hLU
  have he (p : G × ValueField) (hp : p ∈ S) (n : ℤ) (hn : 0 < n) :
      (p.1 < n • x ↔ p.2 < n • y) ∧ (n • x < p.1 ↔ n • y < p.2) := by
    let t : S × ℤ := (⟨p, hp⟩, n)
    rw [zsmul_eq_mul, mul_comm _ y]
    have hn' : 0 < (n : ValueField) := by exact_mod_cast hn
    rcases (hex p hp n hn).lt_or_gt with h | h
    · have h' : p.2 < y * n :=
        (div_lt_iff₀ hn').mp (hyL (val t) ⟨t, ⟨hn, h⟩, rfl⟩)
      exact ⟨iff_of_true h h', iff_of_false h.not_gt h'.not_gt⟩
    · have h' : y * n < p.2 :=
        (lt_div_iff₀ hn').mp (hyU (val t) ⟨t, ⟨hn, h⟩, rfl⟩)
      exact ⟨iff_of_false h.not_gt h'.not_gt, iff_of_true h h'⟩
  refine ⟨y, mem_of_can_adjoin h _ fun p hp n => ?_⟩
  change 0 < p.1 + n • x ↔ 0 < p.2 + n • y
  rcases lt_trichotomy 0 n with hn | rfl | hn
  · simpa [neg_lt_iff_pos_add, add_comm] using (he _ (S.neg_mem hp) n hn).1
  · simpa using h.1 p hp
  · simpa [neg_lt_iff_pos_add, add_comm] using (he p hp (-n) (neg_pos.mpr hn)).2

/-- Relative embedding, from prescribed values on a group mapping into `G`. -/
public theorem exists_embedding_over {A : Type*} [AddGroup A]
    (i : A →+ G) (f : A →+ ValueField)
    (h : ∀ x, 0 < i x ↔ 0 < f x) :
    ∃ g : G →+o ValueField, Function.Injective g ∧ ∀ x, g (i x) = f x := by
  have hs : OrderedGraph (i.prod f).range := by
    rintro _ ⟨x, rfl⟩
    exact h x
  obtain ⟨T, hle, hT⟩ := exists_maximal hs
  choose g hg using total hT
  have hm : StrictMono g := fun x y h => (hT.1.lt_iff (hg x) (hg y)).mp h
  let g' : G →+o ValueField := {
    toFun := g
    map_zero' := hT.1.unique (hg 0) T.zero_mem rfl
    map_add' := fun x y => hT.1.unique (hg (x + y)) (T.add_mem (hg x) (hg y)) rfl
    monotone' := hm.monotone
  }
  exact ⟨g', hm.injective, fun x =>
    hT.1.unique (hg (i x)) (show (i x, f x) ∈ T from hle ⟨x, rfl⟩) rfl⟩

/-- Extend an embedding from a subgroup of a countable ordered group. -/
public theorem exists_embedding_extending (H : AddSubgroup G)
    (f : H →+o ValueField) (hf : Function.Injective f) :
    ∃ g : G →+o ValueField, Function.Injective g ∧ ∀ x : H, g x = f x := by
  apply exists_embedding_over H.subtype f.toAddMonoidHom
  intro x
  change 0 < x ↔ 0 < f x
  have hm : StrictMono f := f.monotone'.strictMono_of_injective hf
  rw [← map_zero f, hm.lt_iff_lt]

variable (G)

/-- Every countable linearly ordered abelian group embeds in `ValueField`. -/
public theorem exists_embedding : ∃ f : G →+o ValueField, Function.Injective f := by
  obtain ⟨g, hg, -⟩ :=
    exists_embedding_over (0 : G →+ G) 0 (by simp)
  exact ⟨g, hg⟩

/-- A countable ordered abelian group embeds into the infinitesimals of the real ultrapower. -/
public theorem exists_infinitesimal_embedding (G : Type*) [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] [Countable G] :
    ∃ e : G →+o ValueField, StrictMono e ∧
      ∀ g b, 0 < b → |e g| < algebraMap ℝ ValueField b := by
  obtain ⟨f, hf⟩ := ValueField.exists_embedding G
  obtain ⟨r, h, -⟩ := ValueField.realizes_countable_cut _ _
    (Set.countable_range f) Set.countable_empty (by simp)
  have hr : 0 < r := h 0 ⟨0, map_zero f⟩
  have hm : StrictMono (fun g => f g / r) := fun _ _ hlt =>
    div_lt_div_of_pos_right
      ((OrderHomClass.monotone f).strictMono_of_injective hf hlt) hr
  let e : G →+o ValueField := {
    toFun g := f g / r
    map_zero' := by simp
    map_add' := by simp [add_div]
    monotone' := hm.monotone }
  have he (g) : e g < 1 := (div_lt_one hr).mpr (h _ ⟨g, rfl⟩)
  refine ⟨e, hm, fun g b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / b)
  have hnb := algebraMap_strictMono ValueField ((div_lt_iff₀ hb).mp hn)
  rw [map_one, map_mul, map_natCast] at hnb
  have hlt (x) : e x < algebraMap ℝ ValueField b := by
    by_contra! hge
    have hx := he (n • x)
    rw [map_nsmul, nsmul_eq_mul] at hx
    exact not_le.mpr (hx.trans hnb) (mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg n))
  exact abs_lt.mpr ⟨by simpa using neg_lt_neg (hlt (-g)), hlt g⟩

end OAI.RingTheory.ValueField
