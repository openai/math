module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Nib
import OAI.ArithmeticGeometry.Langlands.House.Geometry

/-!
# Programming the walk

Integers simulating kicks on each low column; expected signal
from one step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open Real Word Incidence Incidence.Packets Packets.Smooth Panel RankMotion
open scoped Ac Classical
open _root_.NumberField

local notation "G" => AbsGal ℚ
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows G K)
variable {a b n k N : ℕ}
variable {L₀ L : GField} {l : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {η μ T r A B d ε : ℝ}


structure Walk where
  steps : ℕ
  M : ℕ
  bins : ℕ
  δ : ℝ
  τ : ℝ
  size : ℝ
  read : ℝ
  error : ℝ

def deviation (w : Walk) := w.M * w.read + w.error + w.error

structure WalkBudget (L₀ : GField) (η T : ℝ) (a n : ℕ) (ε : ℝ) (w : Walk) : Prop where
  delta : 0 < w.δ
  tau : 0 ≤ w.τ
  tau' : w.τ < 1/2
  bins : 0 < w.bins
  retention : 2 * w.bins * w.δ ≤ 1
  entropy : Nat.card (Rod R n) ≤ w.τ * (1 + w.δ)^w.M
  loss : loss (sharp η T) L₀.d w.δ w.τ w.bins w.steps ≤ ε
  error : 0 < w.error
  size : 0 ≤ w.size
  read : 0 ≤ w.read
  variance : w.steps * (Fintype.card (Axis E) * w.read^2) ≤ w.τ * w.error^2
  room : (w.M * w.size + w.steps * w.size) * (c.C * c.base ^ a) ≤ c.base ^ n
  drift : Fintype.card (Axis E) *
    (deviation w * (axisFactor E * (c.C * c.base ^ a))) ≤ 1

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable (P : Packet l bad η μ T X)

def stamps (g : G) : Rod R n →+ Word K n where
  toFun θ := θ ⬝ᵥ redVec n (R.col g)
  map_zero' := zero_dotProduct _
  map_add' _ _ := add_dotProduct ..

variable (b₀ : Nib E k)

structure Note (g : G) (θ : Rod R n) (z : 𝓞 E) (d : ℝ) : Prop where
  lift : stamps R g θ = c.red n z
  size : house (z:E) ≤ d

def allowed (w : Walk) (g : G) : Set (Rod R n) :=
  { θ | ∃ z, Note c R g θ z w.size ∧ ∀ i, |b₀.received z i| ≤ w.read }

structure Step (n : ℕ) (w : Walk) where
  kick : P.far.I → Rod R n
  z : Idx P.low → P.far.I → 𝓞 E
  note : ∀ i j, P.prob i j ≠ 0 → Note c R (pin P i) (kick j) (z i j) w.size
  read : ∀ i j, P.prob i j ≠ 0 → ∀ l, |b₀.received (z i j) l| ≤ w.read
  drift : ∀ i l, |w.steps * ∑ j, P.prob i j * b₀.received (z i j) l -
    b₀.desired (offset P i) l| ≤ w.error

lemma allow_neg (w) (g : G) (θ : Rod R n) (h : θ ∈ allowed c R b₀ w g) :
    -θ ∈ allowed c R b₀ w g := by
  obtain ⟨z, ⟨lift, size⟩, r⟩ := h
  exact ⟨-z, ⟨by simp [lift], by simpa [House.house_neg]⟩, by simpa⟩

variable {c R b₀} {g : G} {w : Walk}

lemma Note.add {θ φ : Rod R n} {z z' : 𝓞 E} {d d'}
    (h : Note c R g θ z d) (h' : Note c R g φ z' d') :
    Note c R g (θ+φ) (z+z') (d+d') :=
  ⟨by rw [map_add, h.lift, h'.lift, map_add],
   by simpa using (house_add_le (z:E) (z':E)).trans (add_le_add h.size h'.size)⟩

lemma Note.sum {m : ℕ} {θ : Fin m → Rod R n} {z : Fin m → 𝓞 E} {d}
    (h : ∀ i, Note c R g (θ i) (z i) d) :
    Note c R g (∑ i, θ i) (∑ i, z i) (m*d) := by
  suffices ∀ s : Finset (Fin m), Note c R g (s.sum θ) (s.sum z) (s.card*d) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [House.house_zero]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_comm _ 1, add_mul, one_mul]
    exact (h i).add ih

variable (ha : a ≤ n) (budget : WalkBudget c R L₀ η T a n ε w)
include budget

lemma short {θ : Rod R n} (h : Short w.M (allowed c R b₀ w g) θ) :
    ∃ z, Note c R g θ z (w.M*w.size) ∧ ∀ i, |b₀.received z i| ≤ w.M*w.read := by
  obtain ⟨m, f, hm, hf, rfl⟩ := h
  choose z note read using hf
  have t := Note.sum note
  have mono : (m:ℝ) ≤ w.M := by exact_mod_cast hm
  refine ⟨_, ⟨t.lift, t.size.trans (mul_le_mul_of_nonneg_right mono budget.size)⟩, fun i => ?_⟩
  rw [map_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun j _ => read j i)).trans ?_)
  simpa using mul_le_mul_of_nonneg_right mono budget.read

lemma Note.delivered {θ : Rod R n} {z : 𝓞 E}
    (h : Note c R g θ z (w.M*w.size + w.steps*w.size))
    (s) (final : Bool)
    (r : ∀ i, |b₀.received z i - (if final then b₀.desired s i else 0)| ≤ deviation w) :
    let p := b₀.pen c a n N
    Delivered c R p.F (strike R θ) ha g (p.τ s) (if final then p.σ s else p.τ s)
      (Nib.tolls c k) := by
  apply b₀.delivered c R _ _ _ _ z h.lift
  · intro m
    simpa using (house_mul_le (z:E) (c.τ m:E)).trans
      ((mul_le_mul h.size (c.house_τ _) (house_nonneg _) ((house_nonneg _).trans h.size)).trans
        budget.room)
  · exact fun m => (b₀.drift c s z final r m).trans budget.drift

theorem roam (walk : WalkTheorem) (step : Step c R P b₀ n w) :
    Nonempty (Far c R P ha (Nib.tolls c k) ε (b₀.pen c a n N)) := by
  let S i := allowed c R b₀ (n := n) w (pin P i)
  obtain ⟨start, h⟩ := walk P.obs S (fun i => allow_neg c R b₀ w _)
    w.δ w.τ w.bins w.M w.steps budget.delta budget.tau budget.tau' budget.bins budget.retention
    budget.entropy
  let v i j := b₀.received (step.z i j)
  have bound i l : ∑ j, P.prob i j * (v i j l)^2 ≤ w.read^2 := by
    calc
      _ ≤ ∑ j, P.prob i j * (w.read)^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hp : P.prob i j = 0
        · simp [hp]
        · exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (step.read i j hp l)).1
            (abs_le.mp (step.read i j hp l)).2) (P.graph.prob _ _).1
      _ = _ := by rw [← Finset.sum_mul, P.graph.sum, one_mul]
  have var i : w.steps * ∑ l, ∑ j, P.prob i j * (v i j l)^2 ≤ w.τ * w.error^2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => bound i l) (Nat.cast_nonneg _)).trans
      (by simpa using budget.variance)
  obtain ⟨stop, close, term⟩ := h.walk P.graph step.kick
    (fun i j hp => ⟨_, step.note i j hp, step.read i j hp⟩) v budget.error var
  refine ⟨⟨start, stop, _, budget.loss, close, ?_, ?_⟩⟩
  · intro s hs i
    obtain ⟨z, t, r⟩ := short budget (h.short _ hs i)
    refine Note.delivered ha budget ⟨t.lift, t.size.trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) budget.size))⟩ _ false ?_
    intro l; simp
    exact (r l).trans (by unfold deviation; linarith [budget.error])
  · intro s hs i
    obtain ⟨θ, j, hθ, hj, eq, hv⟩ := term s hs i
    obtain ⟨z, t, r⟩ := short budget hθ
    rw [eq]
    refine (t.add (Note.sum fun l => step.note i (j l) (hj l))).delivered ha budget _ true ?_
    intro d
    rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply, ite_eq_left rfl]
    have jh := abs_le.mp (hv d)
    unfold deviation
    dsimp only [v] at jh
    rw [abs_le]
    constructor <;> linarith only [jh, abs_le.mp (r d), abs_le.mp (step.drift i d)]

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
