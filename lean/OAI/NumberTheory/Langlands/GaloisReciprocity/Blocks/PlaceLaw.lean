module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.HaarTest

/-! Equidistribution with uniform averaging over places. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open MeasureTheory.Langlands

open Filter Topology

open _root_.MeasureTheory PNT
open scoped Classical BigOperators

variable {ι : Type} (S : Size ι) (s : Set ι)

namespace Window

def weight (m : Kind) (i : ι) : ℝ :=
  match m with
  | .logs => S.L i
  | .count => 1

def total (m : Kind) (w : Window) := ∑ i ∈ w.band S s, weight S m i

def avg (m : Kind) (P : ι → ℝ) (w : Window) :=
  (∑ i ∈ w.band S s, weight S m i * P i) / w.total S s m

def factor (m : Kind) (w : Window) :=
  match m with
  | .logs => w.len⁻¹
  | .count => Real.log w.b / w.len

lemma rate_eq (m : Kind) (w : Window) (i : ι) :
    w.rate S m i = w.factor m * weight S m i := by
  cases m <;> simp [rate, factor, weight, div_eq_mul_inv, mul_comm]

lemma test_one (m : Kind) (w : Window) :
    w.test S s m (fun _ => (1 : ℝ)) = w.factor m * w.total S s m := by
  simp [test, total, rate_eq, Finset.mul_sum]

lemma factor_pos (m : Kind) (w : Window) : 0 < w.factor m := by
  cases m
  · exact inv_pos.mpr w.len_pos
  · exact div_pos (Real.log_pos w.one_lt) w.len_pos

lemma avg_eq (m : Kind) (P : ι → ℝ) (w : Window) :
    w.avg S s m P = w.test S s m P / w.test S s m (fun _ => (1 : ℝ)) := by
  rw [avg, test_one, test]
  simp only [rate_eq, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (factor_pos ..).ne']

end Window

open Window
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {J : ι → Type} [∀ i, Fintype (J i)]

/-- In joint Sato–Tate the `J i` are places over `i` in the component field.
We test on K with continuous-off-null-set tests invariant under connected
conjugation (in particular continuous class tests). -/
structure PlaceLaw (lab : ∀ i, J i → K) : Prop where
  error : ∃ C > 0, ∀ w : Window, |w.total S s .logs - w.len| ≤ C * err w.b
  pos : ∀ l : Filter Window, Broad l → ∀ m, ∀ᶠ w in l, 0 < total S s m w
  tendsto : ∀ l : Filter Window, Broad l → ∀ m P, Test P →
    (∀ g ∈ connectedComponent (1 : K), ∀ x, P (g*x*g⁻¹) = P x) →
    Tendsto (avg S s m (fun i => 𝔼 j, P (lab i j))) l (𝓝 (∫ x, P x ∂haarProb K))

def Kin (x y : K) : Prop :=
  ∃ g ∈ connectedComponent (1 : K), g*x*g⁻¹ = y

variable [TopologicalSpace.MetrizableSpace K]
variable {A : Type} [Group A] [Finite A] {S s} {k : ι → K} {lab : ∀ i, J i → K}

lemma Moments.place [∀ i, Nonempty (J i)] (h : Moments S s k)
    (q : K →* A) (hq : Function.Surjective q)
    (hk : ∀ g, q g = 1 → g ∈ connectedComponent (1 : K))
    (all : ∀ i ∈ s, ∀ j, IsConj (k i) (lab i j))
    (move : ∀ i ∈ s, ∀ g : K, ∃ e : Equiv.Perm (J i),
      ∀ j, Kin (g * lab i j * g⁻¹) (lab i (e j))) :
    PlaceLaw S s lab := by
  have unit {l} (hl : Broad l) (m : Kind) :
      Tendsto (test S s m (fun _ => (1 : ℝ))) l (𝓝 1) :=
    h.one.test_all h.one (fun _ => le_rfl) hl m
  constructor
  · simpa [total, weight] using h.one.band_bound
  · intro l hl m
    filter_upwards [(unit hl m).eventually_const_lt zero_lt_one] with w hw
    rw [test_one] at hw
    exact pos_of_mul_pos_right hw (factor_pos ..).le
  intro l hl m P ht hp
  let := Fintype.ofFinite A
  choose r hr using hq
  let cen := sym_center q r hr (fun g hg => hp g (hk g hg))
  have t := h.center hl m (ht.sym r).1 cen
  rw [(ht.sym r).2] at t
  have t := t.div (unit hl m) one_ne_zero
  rw [div_one] at t
  refine t.congr (fun w => ?_)
  rw [avg_eq, Pi.div_apply]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := ((mem_band ..).mp hi).2.2
  congr 1
  have shift (g) :
      (𝔼 j, P (g * lab i j * g⁻¹)) = 𝔼 j, P (lab i j) := by
    obtain ⟨e, he⟩ := move i hi g
    unfold Finset.expect
    congr 1
    refine Fintype.sum_equiv e _ _ fun j => ?_
    obtain ⟨z, hz, he⟩ := he j
    rw [← he, hp z hz]
  calc
    _ = 𝔼 j, sym r P (lab i j) := by
      have hsame (j) : sym r P (lab i j) = sym r P (k i) := by
        obtain ⟨g, hg⟩ := isConj_iff.mp (all i hi j)
        rw [← hg, cen]
      simp [hsame]
    _ = _ := by
      unfold sym
      rw [Finset.expect_comm]
      simp_rw [shift]
      simp
