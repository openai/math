module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Salary
public import OAI.NumberTheory.Langlands.UFrame.Snap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Accounting for cube tests

Compare crossing prices and losses in one common unit. To allow unbounded
ambient coupons, work in hyperreals with a monotone linear choice of
representatives modulo infinitesimals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

open Analysis.Langlands
open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I}

theorem smaller_eq {x y : I → ℝ} :
    Smaller U x y ↔ U.snap (U.cls x) ≤ U.snap (U.cls y) := by
  rw [U.snap_le_snap, infinitesimal_iff]
  constructor
  · intro h
    apply or_iff_not_imp_left.mpr
    intro hn n
    have lt := lt_of_not_ge hn
    ultra at lt
    obtain hn|hn := (Nat.eq_zero_or_pos n)
    · simp [hn]
    have hn' : 0 < (n : ℝ) := by positivity
    ultra
    filter_upwards [lt, h ((1/2)/n) (by positivity)] with i h₁ h₂
    rw [abs_of_pos (sub_pos.mpr h₁)]
    have : (x i-y i) * n ≤ 1/2 := (le_div_iff₀ hn').mp (by linarith)
    linarith
  · rintro (h|h) ε he
    · ultra at h
      exact h.mono fun _ hi => le_add_of_le_of_nonneg hi he.le
    obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
    specialize h n
    ultra at h
    filter_upwards [h] with i hi
    rw [div_lt_iff₀ he] at hn
    have : |x i-y i| ≤ ε :=
      le_of_not_gt fun bad => (hi.trans hn).not_ge
        (mul_le_mul_of_nonneg_left bad.le (by positivity))
    linarith [(abs_le.mp this).2]

namespace Cash
variable (c : Cash U)

def exch (x : I → ℝ) := U.snap (U.cls fun i => x i / c.unit i)

lemma min_iff {x : I → ℝ} {r : ℝ} : c.min r x ↔ U.std r ≤ c.exch x := by
  rw [min, smaller_eq]
  exact iff_of_eq (congrArg (· ≤ c.exch x) (U.snap_std _))

lemma max_iff {x : I → ℝ} {r : ℝ} : c.max r x ↔ c.exch x ≤ U.std r := by
  rw [max, smaller_eq]
  exact iff_of_eq (congrArg (c.exch x ≤ ·) (U.snap_std _))

lemma pays_iff {x : I → ℝ} {r : ℝ} : c.pays x r ↔ c.exch x = U.std r := by
  rw [pays, tendsto_order, le_antisymm_iff, ← max_iff, ← min_iff]
  refine ⟨fun ⟨l,r⟩ => ⟨fun ε he => (r _ (lt_add_of_pos_right _ he)).mono fun _ h => h.le,
    fun ε he => (l _ (sub_lt_self _ he)).mono fun _ h => (sub_lt_iff_lt_add.mp h).le⟩, ?_⟩
  rintro ⟨r,l⟩
  constructor <;> intro b hb
  all_goals obtain ⟨d,h₁,h₂⟩ := exists_between hb
  · exact (l _ (sub_pos.mpr h₂)).mono fun i h => by linarith
  · exact (r _ (sub_pos.mpr h₁)).mono fun i h => by linarith

lemma exch_le {x y : I → ℝ} (h : ∀ᶠ i in U.f, x i ≤ y i) : c.exch x ≤ c.exch y :=
  U.snap_mono <| (U.cls_le ..).mpr <| (h.and c.pos).mono fun _ hi =>
    div_le_div_of_nonneg_right hi.1 hi.2.le

lemma exch_eq {x y : I → ℝ} (h : ∀ᶠ i in U.f, x i = y i) : c.exch x = c.exch y :=
  le_antisymm (c.exch_le (h.mono fun _ h => h.le)) (c.exch_le (h.mono fun _ h => h.ge))

lemma exch_zero : c.exch (fun _ => 0) = 0 := by
  unfold exch; rw [← map_zero U.snap]
  congr 1
  ultra with i
  simp

lemma exch_add (x y : I → ℝ) :
    c.exch (fun i => x i + y i) = c.exch x + c.exch y := by
  unfold exch; rw [← map_add]
  congr 1; ultra with i; rw [add_div]

lemma exch_sub (x y : I → ℝ) :
    c.exch (fun i => x i - y i) = c.exch x - c.exch y := by
  unfold exch; rw [← map_sub]
  congr 1; ultra with i; rw [sub_div]

lemma exch_sum {J : Type*} (s : Finset J) (x : J → I → ℝ) :
    c.exch (fun i => ∑ j ∈ s, x j i) = ∑ j ∈ s, c.exch (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exch_zero]
  | insert j s h ih => simp only [Finset.sum_insert h, exch_add, ih]

lemma exch_nonneg {x : I → ℝ} (h : ∀ᶠ i in U.f, 0 ≤ x i) : 0 ≤ c.exch x := by
  rw [← c.exch_zero]
  exact c.exch_le h

lemma exch_const (r : ℝ) : c.exch (fun i => r * c.unit i) = U.std r := by
  rw [exch, ← U.snap_std r]
  congr 1
  ultra
  exact c.pos.mono fun _ h => mul_div_cancel_right₀ _ h.ne'

lemma exch_mul (x : I → ℝ) (r : ℝ) :
    c.exch (fun i => x i * r) = c.exch x * U.std r := by
  unfold exch; rw [← U.snap_mul_std]
  congr 1; ultra with i; rw [div_mul_eq_mul_div]

variable {c}

lemma exch_le_of_forall {x y : I → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → c.exch x ≤ c.exch y + U.std ε) :
    c.exch x ≤ c.exch y := by
  rw [exch, exch, ← smaller_eq]
  intro ε he
  specialize h (ε/2) (half_pos he)
  rw [← c.exch_const (ε/2), ← c.exch_add, exch, exch, ← smaller_eq] at h
  filter_upwards [h (ε/2) (half_pos he), c.pos] with i hi hp
  rw [add_div, mul_div_cancel_right₀ _ hp.ne'] at hi
  linarith

end Cash

variable {H : I → Studio} {X Y Z : Wire H}

abbrev Stock (H : I → Studio) (X : Wire H) := ∀ i, (H i).g.Cut (X i)

abbrev Port (H : I → Studio) (X Y : Wire H) := ∀ i, Mor (X i) (Y i)

def forward (f : Port H X Y) (A : Stock H X) : Stock H Y :=
  fun i => (H i).g.map (f i) (A i)

def back (f : Port H X Y) (B : Stock H Y) : Stock H X :=
  fun i => (H i).g.comap (f i) (B i)

namespace Cash

variable (c : Cash U)

def size (A : Stock H X) := c.exch fun i => (H i).g.size (A i)

def gap (A B : Stock H X) := c.size (A ⊔ B) - c.size B

def cost (A : Stock H X) (f : Port H X Y) (B : Stock H Y) :=
  c.exch fun i => (H i).g.cost (A i) (f i) (B i)

lemma size_mono : Monotone (c.size (H := H) (X := X)) :=
  fun _ _ h => c.exch_le (Eventually.of_forall fun i => (H i).g.size_mono (h i))

lemma modular (A B : Stock H X) :
    c.size (A ⊔ B) + c.size (A ⊓ B) = c.size A + c.size B := by
  unfold size
  rw [← c.exch_add, ← c.exch_add]
  exact c.exch_eq (Eventually.of_forall fun i => (H i).g.modular ..)

lemma gap_inf (A B : Stock H X) :
    c.gap A B = c.size A - c.size (A ⊓ B) := by
  unfold gap; linarith [c.modular A B]

lemma gap_nonneg (A B : Stock H X) : 0 ≤ c.gap A B :=
  sub_nonneg.mpr (c.size_mono le_sup_right)

lemma gap_mono {A A' B B' : Stock H X} (h : A ≤ A') (k : B' ≤ B) :
    c.gap A B ≤ c.gap A' B' := by
  apply le_trans (b := c.gap A' B)
  · exact sub_le_sub (c.size_mono (sup_le_sup_right h B)) le_rfl
  · rw [gap_inf,gap_inf]
    exact sub_le_sub le_rfl (c.size_mono (inf_le_inf_left A' k))

lemma gap_triangle (A B D : Stock H X) :
    c.gap A D ≤ c.gap A B + c.gap B D := by
  have u := c.gap_mono (le_refl A) (le_sup_left (a := B) (b := D))
  have v := c.size_mono (sup_le_sup (le_refl A) (le_sup_right (a := B) (b := D)))
  unfold gap at *; linarith

@[simp] lemma gap_self (A : Stock H X) : c.gap A A = 0 := by simp [gap]

lemma gap_eq_zero {A B : Stock H X} (h : A ≤ B) : c.gap A B = 0 := by
  rw [gap,sup_of_le_right h,sub_self]

lemma gap_sub_swap (A B : Stock H X) :
    c.gap A B - c.gap B A = c.size A - c.size B := by
  unfold gap; rw [sup_comm B]; abel

lemma cost_forward (A : Stock H X) (f : Port H X Y) (B : Stock H Y) :
    c.cost A f B = c.gap (forward f A) B := c.exch_sub ..

lemma cost_back (A : Stock H X) (f : Port H X Y) (B : Stock H Y) :
    c.cost A f B = c.gap A (back f B) := by
  rw [gap_inf, size, size, ← c.exch_sub]
  exact c.exch_eq (Eventually.of_forall fun i => (H i).g.cost_comap ..)

lemma cost_loss (A A' : Stock H X) (f : Port H X Y) (B B' : Stock H Y) :
    c.cost A f B ≤ c.cost A' f B' + c.gap A A' + c.gap B' B := by
  rw [cost_forward]
  apply (c.gap_triangle _ B' _).trans
  rw [← cost_forward,cost_back,cost_back,add_comm _ (c.gap A A')]
  exact add_le_add (c.gap_triangle ..) le_rfl

lemma cost_triangle (A : Stock H X) (f : Port H X Y) (B : Stock H Y)
    (g : Port H Y Z) (D : Stock H Z) :
    c.cost A (fun i => f i ≫ₐ g i) D ≤ c.cost A f B + c.cost B g D := by
  rw [c.cost_forward A f, c.cost_back B]
  suffices c.cost A (fun i => f i ≫ₐ g i) D = c.cost (forward f A) g D by
    rw [this,cost_back]
    exact c.gap_triangle ..
  exact c.exch_eq (Eventually.of_forall fun i => (H i).g.cost_seq ..)

end Cash
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
