module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# A spliced packet retract

In the kite, for a bank of intermediate low markers, we:
* Set up a packet at a common target mass, spread uniformly over the bank.
* Map onto copies packets for **each side** by split epis. Thus no rounds
  through the bank are needed beyond a single row insertion on each side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open Supply

variable {B : Bench} (R : Graded B.N Grade)
  {q : Pkt B.N Grade} {J : q.idx → Fidx}
  {r : B.S.Region}

def Shed {p : Pkt B.N Grade} (r : B.S.Region) (g : Mat R B.A q p) :=
  (∀ j k, B.s.Supports r (g.at j k).arr) ∧ ∃ f, Mat.seq f g = Mat.id _ _ _

theorem Straight.splice (hr : B.S.Bank r) {u : Fidx}
    (e : u ≃ ((i : q.idx) × (J i)))
    (t : ∀ i, J i → Atom B.N Grade)
    (mono : ∀ i j, (t i j).g = (q.term i).g)
    (bound : ∀ i, ∑ j, B.rank (t i j).aux ≤ B.rank (q.term i).aux) :
    ∃ g : Mat R B.A q ⟨u,fun j => t (e j).1 (e j).2⟩, Shed R r g := by
  let p : Pkt B.N Grade := ⟨u,fun j => t (e j).1 (e j).2⟩
  let φ (j : p.idx) : q.idx := (e j).1
  let x i : Pkt B.N Grade := ⟨J i,t i⟩
  let y i := Pkt.single (q.term i)
  let uno i : Unique (y i).idx := inferInstanceAs (Unique Unit)
  choose f g _ hg eq using fun i => Straight.split R (p := x i) (q := y i)
    (mono i) (fun _ => rfl) hr (by
      nth_rw 2 [Fintype.sum_unique]
      exact bound i)
  have run i j k : ((f i).at j ()).seq ((g i).at () k) = (Mat.id R B.A (x i)).at j k := by
    rw [← eq,Mat.seq_at,Fintype.sum_unique]
    rfl
  let a : Mat R B.A p q := .rows φ fun j => (f _).at (e j).2 ()
  let b : Mat R B.A q p := .cols φ fun j => (g _).at () (e j).2
  refine ⟨b,fun i k => ?_,a,Mat.eq_id _ (fun j => ?_) (fun j k ne => ?_)⟩
  · unfold b
    by_cases h : φ k = i
    · subst i; rw [Mat.cols_same]; apply hg
    · rw [Mat.cols_ne _ _ h]; exact B.s.supports_zero ..
  · unfold a b
    rw [Mat.rows_seq_at,Mat.cols_same,run,Mat.id_same]
  · unfold a b
    rw [Mat.rows_seq_at]
    have d := e.injective.ne ne
    let row (z : Σ i, (J i)) :=
      onlyAt (β := fun w => Ent R B.A (q.term w) (t z.1 z.2)) z.1 ((g z.1).at () z.2)
    change ((f _).at (e j).2 ()).seq (row (e k) (e j).1) = (0 : Ent _ _ (t _ (e j).2) (t _ (e k).2))
    generalize e j = l, e k = m at d ⊢
    obtain ⟨i,j⟩ := l
    obtain ⟨i',k⟩ := m
    dsimp only [row]
    by_cases h : i' = i
    · subst i'; rw [onlyAt_same,run,Mat.id_ne]
      exact fun z => d (congrArg _ z)
    · rw [onlyAt_ne _ _ h,Ent.seq_zero]

namespace Kite

def castAux (B : Bench) (z : ℝ) : B.N :=
  (B.has_rank (z ⊔ 0) le_sup_right).choose

theorem rank_cast (B : Bench) {z : ℝ} (h : 0 ≤ z) : B.rank (castAux B z) = z :=
  ((B.has_rank _ le_sup_right).choose_spec).trans (sup_eq_left.mpr h)

variable (B) (s : Scale) (b : Bank) (m : Marker)

@[instance_reducible]
def core (z : ℝ) : Pkt B.N Grade :=
  ⟨.fin b.n,fun j => ⟨deg (b.word j), castAux B (z / (b.n * s.unit (b.mark j)))⟩⟩

theorem rank_core {z} (h : 0 ≤ z) (j) :
    B.rank ((core B s b z).term j).aux = z / (b.n * s.unit (b.mark j)) :=
  rank_cast _ (div_nonneg h (mul_nonneg (Nat.cast_nonneg _) (s.unit_pos _).le))

theorem core_mass {z} (h : 0 ≤ z) (pos : 0 < b.n) :
    (∑ j : Fin b.n, B.rank ((core B s b z).term j).aux * s.unit (b.mark j)) = z := by
  simp only [rank_core _ _ _ h, div_mul_eq_div_div, div_mul_cancel₀ _ (s.unit_pos _).ne']
  simp [mul_div_cancel₀ z (Nat.cast_ne_zero.mpr pos.ne')]

variable {B s b m}

theorem core_ghost (hr : B.S.Bank r) (X : B.N) {z : ℝ} (h : s.unit m * B.rank X ≤ z)
    {u : Fidx} (e : u ≃ b.Copies s m) :
    let p : Pkt B.N Grade := ⟨u, fun j => ⟨deg (b.word (e j).1), X⟩⟩
    ∃ g : Mat R B.A (core B s b z) p, Shed R r g := by
  refine Straight.splice (J := fun i => .fin (b.copies s m i))
    (q := core B s b z) R hr e (fun i _ => ⟨deg (b.word i), X⟩) (fun _ _ => rfl) ?_
  intro i
  change ∑ _j : Fin (b.copies s m i), B.rank X ≤ _
  have d := mul_nonneg (Nat.cast_nonneg b.n) (s.unit_pos (b.mark i)).le
  have x := B.rank_nonneg X
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    rank_core _ _ _ ((mul_nonneg (s.unit_pos _).le x).trans h)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (Nat.floor_le (div_nonneg (s.unit_pos _).le d)) x) ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h d

variable (s b m)

def retained :=
  (∑ j, (b.copies s m j : ℝ) * s.unit (b.mark j)) / s.unit m

theorem ghost_mass {u : Fidx} (e : u ≃ b.Copies s m) (x : ℝ) :
    (∑ j, x * s.unit (b.mark (e j).1)) = s.unit m * x * retained s b m := by
  rw [← Finset.mul_sum,Equiv.sum_comp e (fun j => s.unit (b.mark j.1)),
    Fintype.sum_sigma, retained,mul_comm _ x,mul_assoc,mul_div_cancel₀ _ (s.unit_pos _).ne']
  simp

theorem clipped (pos : 0 < b.n) :
    |retained s b m - 1| ≤ b.ratio s m := by
  have pos : (b.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  unfold retained Bank.ratio
  rw [← div_self (s.unit_pos m).ne', ← sub_div, abs_div, abs_of_pos (s.unit_pos _)]
  refine div_le_div_of_nonneg_right ?_ (s.unit_pos _).le
  have e : s.unit m = ∑ _ : Fin b.n, s.unit m / b.n := by simp [mul_div_cancel₀ _ pos]
  rw [e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  have p := s.unit_pos (b.mark j)
  rw [Bank.copies,div_mul_eq_div_div, ← div_mul_cancel₀ (s.unit m / b.n) p.ne']
  simp only [mul_div_cancel_right₀ _ p.ne', ← sub_mul, abs_mul, abs_of_pos p]
  refine mul_le_of_le_one_left p.le ?_
  rw [abs_sub_comm]
  have := s.unit_pos m
  exact abs_le.mpr
    ⟨(neg_nonpos.mpr zero_le_one).trans (sub_nonneg.mpr (Nat.floor_le (by positivity))),
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le⟩

end Kite

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
