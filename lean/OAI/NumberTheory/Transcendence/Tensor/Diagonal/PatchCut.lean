module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchDecoder
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Signed generation on a cut

We use a dissociation argument to produce a small set of
representative inputs generating slices with signed coefficients.
This avoids basis arguments or explicit transition formulas for
interval contractions.

Specifically, consider a cut where the integer target is a sum of
separable pieces of bounded bit length. Slice relations can be tested
componentwise by testing *one* coordinate per piece, giving a
bounded-size summary vector. We take a maximal dissociated subset of
these vectors, working modulo a power of two chosen large enough;
its size is bounded in terms of the number of pieces and the bit
bound.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

private theorem dissociated_size {A : Type} [AddCommGroup A] [Fintype A]
    (u : Finset A) (hu : AddDissociated (u : Set A)) :
    2^u.card ≤ Fintype.card A := by
  rw [← Finset.card_powerset, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun t => ∑ x ∈ t.val, x)
    (fun t s e => Subtype.ext (hu (Finset.mem_powerset.mp t.property)
      (Finset.mem_powerset.mp s.property) e))

theorem signed_family {X T : Type} [Fintype X] [Fintype T]
    (φ : X → T → ℤ) {b d : ℕ}
    (hb : ∀ x t, |φ x t| ≤ 2^b)
    (hT : (b+d+2) * Fintype.card T ≤ 2^d) :
    ∃ (I : Type) (_ : Fintype I) (rep : I → X),
      Fintype.card I ≤ 2^d ∧
      ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧
        ∀ t, φ x t = ∑ i, φ (rep i) t * c i := by
  classical
  let m := 2^(b+d+2)
  have : NeZero m := ⟨(Nat.two_pow_pos _).ne'⟩
  let f (x) (t) : ZMod m := φ x t
  obtain ⟨s,hs,hc,h⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated
      (s := Finset.univ.image f) (d := 2^d) fun u _ hu => by
        have h := dissociated_size u hu
        rw [Fintype.card_fun, ZMod.card] at h
        change 2^u.card ≤ (2^(b+d+2)) ^ Fintype.card T at h
        rw [← pow_mul,
          pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at h
        exact h.trans hT
  choose rep _ e using fun i : s => Finset.mem_image.mp (hs i.property)
  have hc' : Fintype.card s ≤ 2^d := by simpa
  refine ⟨s, inferInstance, rep, hc', fun x => ?_⟩
  obtain ⟨c,hsign,eq⟩ := Finset.mem_addSpan.mp <| h (Finset.mem_image_of_mem f (Finset.mem_univ x))
  have hsign' (i : s) : |c i| ≤ 1 := by rcases hsign i with h|h|h <;> simp [h]
  refine ⟨fun i => c i, hsign', fun t => ?_⟩
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (m := m)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_eq_zero]
    change f x t = ∑ i : s, f (rep i) t * c i
    rw [← eq, ← s.sum_attach, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, zsmul_eq_mul, e, mul_comm]
  · have hsum : ∑ i : s, |φ (rep i) t * c i| ≤ 2^d * (2:ℤ)^b := by
      refine (Finset.sum_le_sum (g := fun _ => (2:ℤ)^b) (fun i _ => ?_)).trans ?_
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hsign' i)).trans (hb ..)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
    refine (abs_sub ..).trans_lt <| (add_le_add (hb x t)
      ((Finset.abs_sum_le_sum_abs ..).trans hsum)).trans_lt ?_
    simp only [m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    nlinarith only [show 0 < (2:ℤ)^b by positivity, one_le_pow₀ (n := d) (show 1 ≤ (2:ℤ) by decide)]

variable {w s : ℕ}

theorem spanned_of_decomp {τ : Bdy w s → ℤ} {b d : ℕ}
    {l : List (Fin s)} {T : Type} [Fintype T] (piece : T → Bdy w s → ℤ)
    (sum : ∀ x, τ x = ∑ t, piece t x)
    (bound : ∀ t x, |piece t x| ≤ 2^b)
    (rect : ∀ t x y, piece t (splice l x y) * piece t (splice l y x) =
      piece t x * piece t y)
    (hT : (b+d+2) * Fintype.card T ≤ 2^d) :
    Spanned τ d l := by
  classical
  let p (t) := if h : ∃ x, piece t x ≠ 0 then h.choose else default
  let φ x t := piece t (splice l x (p t))
  obtain ⟨I,_,rep,hI,h⟩ := signed_family φ (fun _ _ => bound ..) hT
  refine spanned_of_small_family rep hI fun x => ?_
  obtain ⟨c,hc,eq⟩ := h x
  refine ⟨c,hc,fun z => ?_⟩
  simp only [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hz : ∃ a, piece t a ≠ 0
  · have hp : piece t (p t) ≠ 0 := by simpa only [p, dite_eq_left hz] using hz.choose_spec
    have factor (y) :
        piece t (splice l y z) * piece t (p t) =
          φ y t * piece t (splice l (p t) z) := by
      rw [← rect]
      unfold φ
      congr 2 <;> funext <;> simp +contextual [splice]
    apply mul_right_cancel₀ hp
    rw [factor, eq, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_right_comm _ (c i) _, ← factor, mul_right_comm]
  · push Not at hz
    simp [hz]

/-! ## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/

def Noncrossing (chord : ℕ → ℕ → Prop) : Prop :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False

/-- The chord (a,b) can coexist with all selected chords. -/
def Allowed (chord : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i j, chord i j → (¬ (a < i ∧ i < b ∧ b < j)) ∧ (¬ (i < a ∧ a < j ∧ j < b))

variable {chord : ℕ → ℕ → Prop} {a b : ℕ}

theorem Allowed.split (h : Allowed chord a b) (hplan : Noncrossing chord) (hab : a+1 < b) :
    ∃ m, a < m ∧ m < b ∧ Allowed chord a m ∧ Allowed chord m b := by
  classical
  let P (m) := m = a+1 ∨ chord a m
  let m := Nat.findGreatest P (b-1)
  have ham : a < m := Nat.le_findGreatest (by omega) (show P (a+1) from .inl rfl)
  have hmb : m < b := by
    have : m ≤ b-1 := Nat.findGreatest_le _
    omega
  have hm : P m := Nat.findGreatest_spec (by omega) (show P (a+1) from .inl rfl)
  have hl : Allowed chord a m := by
    intro i j hij
    rcases hm with e|e
    · omega
    · exact ⟨fun ⟨x,y,z⟩ => hplan _ _ _ _ x y z e hij,
             fun ⟨x,y,z⟩ => hplan _ _ _ _ x y z hij e⟩
  refine ⟨m,ham,hmb,hl,fun i j hij => ?_⟩
  have hab' := h i j hij
  have hl' := hl i j hij
  refine ⟨by omega, fun hc => ?_⟩
  have : i = a := by omega
  subst i
  exact Nat.not_le_of_gt hc.2.1 (Nat.le_findGreatest (by omega) (show P j from .inr hij))

/-- Boundary list over [a,b). -/
def interval (s a b : ℕ) : List (Fin s) := ((List.ofFn id).take b).drop a

theorem mem_interval (i : Fin s) : i ∈ interval s a b ↔ a ≤ i.val ∧ i.val < b := by
  rw [interval, List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    simp only [List.getElem_take, List.getElem_ofFn, id_eq]
    simp only [List.length_take,List.length_ofFn] at h
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨i.val-a, by rw [List.length_take,List.length_ofFn]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_ofFn, id_eq]
    exact Fin.ext (by dsimp; omega)

theorem interval_append {m : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    interval s a b = interval s a m ++ interval s m b := by
  have t : (interval s a b).take (m-a) = interval s a m := by
    simp only [interval, List.drop_take, List.take_take, min_eq_left (show m-a ≤ b-a by omega)]
  have d : (interval s a b).drop (m-a) = interval s m b := by
    simp only [interval, List.drop_drop, Nat.add_sub_of_le ham]
  rw [← t, ← d, List.take_append_drop]

theorem thin_noncrossing {τ : Bdy w s → ℤ} {d N : ℕ}
    (hplan : Noncrossing chord) (hs : 0 < s) (hsN : s ≤ N)
    (hc : ∀ i j, chord i j → j < N)
    (hspan : ∀ a b, Allowed chord a b → Spanned τ d (interval s a b)) :
    Thin τ d (List.ofFn id) := by
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → Allowed chord a b →
      Thin τ d (interval s a b) by
    have hall : Allowed chord 0 N := fun i j hij => by have := hc i j hij; omega
    have he : interval s 0 N = List.ofFn id := by
      rw [interval, List.drop_zero, List.take_of_length_le (by simpa)]
    rw [← he]
    exact this N 0 N hs (by omega) (by omega) hall
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b ha hab hlen h
    by_cases hspl : a+1 < b
    · obtain ⟨m,ham,hmb,hL,hR⟩ := h.split hplan hspl
      have h₁ := ih a m ha ham (by omega) hL
      rw [interval_append ham.le hmb.le]
      by_cases hm : m < s
      · refine h₁.fork (ih m b hm hmb (by omega) hR) ?_ ?_
        · intro i h₁ h₂
          rw [mem_interval] at h₁ h₂
          omega
        · rw [← interval_append ham.le hmb.le]
          exact hspan a b h
      · have : interval s m b = [] := by
          apply List.length_eq_zero_iff.mp
          rw [interval, List.length_drop, List.length_take, List.length_ofFn]
          omega
        rwa [this, List.append_nil]
    · have hone : (interval s a b).length = 1 := by
        rw [interval, List.length_drop, List.length_take, List.length_ofFn]
        omega
      obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp hone
      rw [hk]
      apply Thin.leaf
      rw [← hk]
      exact hspan a b h

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
