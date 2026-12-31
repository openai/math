module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Error
public import OAI.NumberTheory.Langlands.Recording.Shear
import Mathlib.Tactic.Linarith

/-! # Cheap orthogonalization -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open Recording
open scoped Ac

variable {E : Ac.{0}} [Abel E] {L B : Type} [LinearOrder B]

section Local
variable {T : E} (p : L → B) (f : Set L → Sb T)

public structure Projects (V : Sb T) (g : Mor T T) : Prop where
  mem (x) : g x ∈ V
  fix {x} : x ∈ V → g x = x

/-- Partial system, and total projection. -/
structure System (s : Finset B) (u : Mor T T) (q : B → Mor T T) : Prop where
  total : Projects (f (p ⁻¹' ↑s)) u
  piece (b) : b ∈ s → Piece p f b (q b)
  orth (a b) : a ∈ s → b ∈ s → a ≠ b → ∀ x, q a (q b x) = 0
  image (b) : b ∈ s → ∀ x, q b x ∈ f (upto p b)
  absorb (b) : b ∈ s → ∀ x, q b (u x) = q b x

variable {p f}

lemma nil (w : Window p f) : System p f ∅ 0 0 where
  total := by
    simp only [Finset.coe_empty, Set.preimage_empty, w.lo]
    exact ⟨by simp, by simp⟩
  piece := by simp
  orth := by simp
  image := by simp
  absorb := by simp

lemma extend (w : Window p f) {s u q} (h : System p f s u q) (b)
    (hs : ∀ a, a ∈ s ↔ a < b) {g} (hg : Projects (f (upto p b)) g)
    (k) (hk : k = g - g ≫ₐ u)
    (r : B → Mor T T) (new : r b = k) (old : ∀ a ∈ s, r a = q a) :
    System p f (insert b s) (u + k) r := by
  have hu := h.total
  rw [lower_pre p b s hs] at hu
  have im (x) : k x ∈ f (upto p b) := by
    rw [hk, Mor.sub_apply, Mor.seq_apply]
    exact Sb.sub_mem _ (hg.mem _) (w.mono (pre_sub ..) (hu.mem _))
  have pk : Piece p f b k := by
    constructor
    · intro x hx
      rw [hk, Mor.sub_apply, Mor.seq_apply, hg.fix hx, sub_sub_cancel]
      exact hu.mem _
    · intro x hx
      rw [hk, Mor.sub_apply, Mor.seq_apply, hg.fix (w.mono (pre_sub ..) hx), hu.fix hx, sub_self]
  have zero (a) (ha : a ∈ s) (x) : q a (k x) = 0 := by
    rw [hk, Mor.sub_apply, Mor.seq_apply, Mor.map_sub, h.absorb a ha, sub_self]
  constructor
  · rw [lower_upto p b s hs]
    constructor
    · intro x
      rw [Mor.add_apply]; exact Sb.add_mem _ (w.mono (pre_sub ..) (hu.mem _)) (im _)
    · intro x hx
      rw [hk, Mor.add_apply, Mor.sub_apply, Mor.seq_apply, hg.fix hx, add_sub_cancel]
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rw [new]; exact pk
    · rw [old a ha]; exact h.piece a ha
  · intro a c ha0 hc0 hn x
    rcases Finset.mem_insert.mp ha0 with rfl|ha <;>
      rcases Finset.mem_insert.mp hc0 with rfl|hc
    · contradiction
    · rw [new, old c hc]
      have sub : upto p c ⊆ pre p a := fun _ h => lt_of_le_of_lt h ((hs _).mp hc)
      exact pk.kill (w.mono sub (h.image c hc _))
    · rw [new, old a ha]; exact zero a ha _
    · rw [old a ha, old c hc]; exact h.orth a c ha hc hn x
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rw [new]; exact im
    · rw [old a ha]; exact h.image a ha
  · intro a ha x
    rw [Mor.add_apply, Mor.map_add]
    rcases Finset.mem_insert.mp ha with rfl|ha
    · have uk : u (k x) = 0 := by
        rw [hk, Mor.sub_apply, Mor.seq_apply, Mor.map_sub, hu.fix (hu.mem _), sub_self]
      rw [new, pk.kill (hu.mem _), zero_add]
      nth_rw 1 [hk]
      rw [Mor.sub_apply, Mor.seq_apply, hg.fix (im _), uk, sub_zero]
    · rw [old a ha, zero a ha, add_zero, h.absorb a ha]

end Local

variable {I : Type} [Tensor E] [Measured E] [QLinear E]
  {m : Motion I E} {A : Room I E} {μ : ℝ}

private lemma shear_step (R : m.Rules A) (hμ : 0 ≤ μ) (n : ℕ) (u g : A.End)
    (hu : m.shear A u ≤ 40^n * μ) (hg : m.shear A g ≤ μ) :
    let k := g - A.thenDo g u
    m.shear A (u+k) ≤ 40^(n+1) * μ ∧ m.shear A k ≤ 40^(n+1) * μ := by
  intro k
  have hn := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 40^n from one_le_pow₀ (by norm_num)) hμ
  have hk : m.shear A k ≤ m.shear A g + m.shear A (A.thenDo g u) := by
    unfold k
    rw [sub_eq_add_neg]
    exact (R.add ..).trans (by rw [R.neg])
  rw [pow_succ]
  constructor <;> linarith [R.thenDo g u, R.add u k]

public lemma orthogonalize [Fintype B]
    (R : m.Rules A) (hμ : 0 ≤ μ) {p : L → B} {f : ∀ i j, Set L → Sb (A.pair i j)}
    (w : ∀ i j, Window p (f i j))
    (hg : ∀ b, ∃ g, m.shear A g ≤ μ ∧ ∀ i j, Projects (f i j (upto p b)) (g i j)) :
    ∃ q : B → A.End, (∀ b, m.shear A (q b) ≤ 40 ^ Fintype.card B * μ) ∧
      ∀ i j, Splits p (f i j) (fun b => q b i j) := by
  let P (s : Finset B) := ∃ (u : A.End) (q : B → A.End),
    m.shear A u ≤ 40 ^ s.card * μ ∧ (∀ b, m.shear A (q b) ≤ 40 ^ s.card * μ) ∧
    ∀ i j, System p (f i j) s (u i j) (fun b => q b i j)
  suffices P Finset.univ by
    obtain ⟨u,q,-,hq,h⟩ := this
    exact ⟨q,hq,fun i j => ⟨fun b => (h i j).piece b (Finset.mem_univ _),
      fun {a b} => (h i j).orth a b (Finset.mem_univ _) (Finset.mem_univ _)⟩⟩
  refine lower_chain P ⟨0,fun _ => 0,by simpa [R.zero],fun _ => by simpa [R.zero],
    fun i j => nil (w i j)⟩ ?_

  rintro s b hs ⟨u,q,hu,hq,h⟩
  obtain ⟨g,hg,hproj⟩ := hg b
  let k := g - A.thenDo g u
  let r a := if a = b then k else q a
  obtain ⟨hu',hk⟩ := shear_step R hμ s.card u g hu hg
  unfold P
  rw [Finset.card_insert_of_notMem (by simp [hs])]
  refine ⟨u + k,r,hu',fun a => ?_,fun i j => ?_⟩
  · unfold r
    split
    · exact hk
    · exact (hq a).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hμ)
  · exact extend (w i j) (h i j) b hs (hproj i j) (k i j) rfl _
      (by simp [r]) (fun a ha => by simp [r, ((hs a).mp ha).ne])

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

/-! # Room theorem: cheap projections and pure actions imply cheap signs -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open Recording
open scoped Ac

noncomputable def rate (n : ℕ) : ℝ := (n+1) * (600 * 40^n)

lemma rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

variable {E : Ac.{0}} [Abel E] [Tensor E] [Measured E] [QLinear E]
    {I B : Type} [Fintype B] {m : Motion I E} {A : Room I E} {μ : ℝ}

omit [Fintype B] in
private lemma shear_sum (R : m.Rules A) (s : Finset B) (g : B → A.End) (c : ℝ)
    (h : ∀ b, m.shear A (g b) ≤ c) :
    m.shear A (∑ b ∈ s, g b) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [R.zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm _ c]
    exact (R.add ..).trans (add_le_add (h _) ih)

private lemma shear_rotate (R : m.Rules A) {n : ℕ} (hn : Fintype.card B ≤ n)
    (hμ : 0 ≤ μ) {q g : B → A.End}
    (hq : ∀ b, m.shear A (q b) ≤ 40 ^ Fintype.card B * μ)
    (hg : ∀ b, m.shear A (g b) ≤ μ) :
    m.shear A (fun i j => rotate (fun b => q b i j) (fun b => g b i j)) ≤ rate n * μ := by
  let v b := A.thenDo (q b) (A.thenDo (g b) (q b))
  have h (b) : m.shear A (v b) ≤ 600 * 40^n * μ := by
    have h1 : m.shear A (q b) ≤ 40^n * μ :=
      (hq b).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hμ)
    have h2 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 40^n from one_le_pow₀ (by norm_num)) hμ
    refine (R.thenDo ..).trans ?_
    linarith [hg b, R.thenDo (g b) (q b)]
  have he : ∑ b, v b = fun i j => rotate (fun b => q b i j) (fun b => g b i j) := by
    funext i j; rw [Finset.sum_apply, Finset.sum_apply]; rfl
  rw [← he, rate, mul_assoc]
  refine (shear_sum R Finset.univ v _ h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa using (le_add_of_le_of_nonneg (Nat.cast_le (α := ℝ) |>.mpr hn) zero_le_one)

private lemma cheap_cost (R : m.Rules A) {L δ c ρ ε r : ℝ} (hm : m.Good L δ)
    (hA : A.Pos) (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (he : 3 * (r + L * √ρ) ≤ ε)
    (s a : A.End) (hs : A.thenDo s s = A.id)
    (ha : m.shear A a ≤ r) (hd : A.Small (s - a) (ρ + c)) :
    m.cost A s ≤ ε + 100 * L * √c := by
  refine (R.involution _ hs).trans ?_
  have h1 := R.add (s - a) a
  rw [sub_add_cancel] at h1
  have h2 := hm.support A _ _ (add_nonneg hρ hc) hA hd
  have h3 : √(ρ + c) ≤ √ρ + √c := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hc, Real.sq_sqrt hρ, mul_nonneg (Real.sqrt_nonneg ρ) (Real.sqrt_nonneg c)]
  linarith [mul_le_mul_of_nonneg_left h3 hL, mul_nonneg hL (Real.sqrt_nonneg c)]

variable [LinearOrder B] {J : Type} [Fintype J] [LinearOrder J]

/-- Two cheap primitives at every bucket: prefix projection and pure sign action. -/
structure Tools (m : Motion I E) (μ : ℝ)
    (p : J → B) (f : (i j : I) → Set J → Sb (A.pair i j)) (H : Set (J → Bool)) : Prop where
  project (b : B) : ∃ g, m.shear A g ≤ μ ∧ ∀ i j, Projects (f i j (upto p b)) (g i j)
  signs (b : B) (d : I → J → Bool) : (∀ i, d i ∈ H) →
    ∃ g, m.shear A g ≤ μ ∧ ∀ i j, Acts p (f i j) b (d i) (g i j)

lemma finale [Flex E] (R : m.Rules A) {L δ cost ρ ε : ℝ} (hm : m.Good L δ)
    (hA : A.Pos) (hc : 0 ≤ cost) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    {n : ℕ} (hn : Fintype.card B ≤ n)
    (hμ : 0 ≤ μ) (he : 3 * (rate n * μ + L * √ρ) ≤ ε)
    {p : J → B} (hp : Monotone p) {H : Set (J → Bool)} (hH : IsCode H)
    {f} {P : A.PairLayers J} (hw : ∀ i j, Settled p (f i j) (P i j) (len E) H ρ cost)
    (ht : Tools m μ p f H) :
    Room.CheapLeft P m (ε + 100 * L * √cost) := by
  obtain ⟨q,hq,s⟩ := orthogonalize R hμ (fun i j => (hw i j).window) ht.project
  choose e small using fun i j => (hw i j).furnish hp (s i j)

  refine ⟨e,H,hH,fun d hd => ?_⟩
  choose g hg acts using fun b => ht.signs b d hd
  refine cheap_cost R hm hA hc hρ hL he _ _ (funext fun i => funext fun j =>
    Room.signs_sq ..) (shear_rotate R hn hμ hq hg) ?_
  intro i j
  exact small i j (d i) (hd i) _ (fun b => acts b i j)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
