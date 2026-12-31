module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.API
import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Crack
import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Descent

/-!
# The connectivity theorem
-/

noncomputable section

/-! ## A widely spaced diagonal target for paths with bounded poles -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

namespace Target

def spread (n : ℕ) (m : ℤ) : Vec n :=
  fun i => (n*m + 2*m) * i.val

def budget (n : ℕ) (m : ℤ) : ℤ := n*m + 2 * total (spread n m)

variable {n : ℕ} [NeZero n] {m : ℤ}

def aim (n : ℕ) [NeZero n] (m d : ℤ) : Vec n :=
  spread n m + basis 0 (min d (n*m) - total (spread n m))

omit [NeZero n] in
lemma spread_nn (hm : 0 ≤ m) (i : Fin n) : 0 ≤ spread n m i := by
  unfold spread
  positivity

omit [NeZero n] in
lemma total_nn (hm : 0 ≤ m) : 0 ≤ total (spread n m) :=
  Finset.sum_nonneg fun _ _ => spread_nn hm _

lemma m_le (hm : 0 ≤ m) : m ≤ (n:ℤ)*m := by
  have pos : 1 ≤ (n:ℤ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  simpa using mul_le_mul_of_nonneg_right pos hm

omit [NeZero n] in
lemma nm_le_budget (hm : 0 ≤ m) : n*m ≤ budget n m :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (total_nn hm))

lemma aim_total {d : ℤ} (hd : d ≤ n*m) : total (aim n m d) = d := by
  simp [total, aim, basis, Finset.sum_add_distrib, min_eq_left hd]

lemma aim_mono (n : ℕ) [NeZero n] (m : ℤ) : Monotone (aim n m) := by
  intro d e le i
  by_cases i=0
  · simp [aim, basis, *]
  · simp [aim, basis, *]

lemma space (hm : 0 ≤ m) (d : ℤ) {i j : Fin n} (ij : i < j) :
    aim n m d i + 2*m ≤ aim n m d j := by
  have ns : 0 ≤ (n:ℤ)*m := by positivity
  have h : spread n m i + (n*m + 2*m) ≤ spread n m j := by
    have : (i.val:ℤ)+1 ≤ j.val := by omega
    simpa [spread, mul_add] using mul_le_mul_of_nonneg_left this
      (by positivity : (0:ℤ) ≤ n*m+2*m)
  have t := total_nn (n := n) hm
  have j0 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) ij).ne'
  simp only [aim, Pi.add_apply, basis, ite_eq_right j0]
  split <;> omega

lemma mass_aim (hm : 0 ≤ m) {d : ℤ} (hd : |d| ≤ n*m) :
    mass (aim n m d) ≤ budget n m := by
  let S := spread n m
  calc
    _ ≤ ∑ i, (S i + basis 0 (n*m + total S) i) := by
      have t := total_nn (n := n) hm
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := spread_nn hm i
      obtain ⟨lo, up⟩ := abs_le.mp hd
      simp only [aim, Pi.add_apply, basis, S]
      rw [abs_le]
      split <;> omega
    _ = _ := by simp [S, basis, Finset.sum_add_distrib, budget, total]; ring

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [PerfectRing R p] [ZeroCast R p]

lemma fixed (hm : 0 ≤ m) (d : ℤ) {A : Mat n p R} {ℓ} (r : Rect ℓ A) (ha : Size (2*m) A) :
    Bound 0 ((diag p R (aim n m d))⁻¹ * (r.bump * diag p R (aim n m d))) := by
  let g := diag p R (aim n m d)
  have h : Size 0 ((g⁻¹).val * (A * g.val)) := by
    intro i j
    rw [← diag_neg, diag_val, diag_val, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases c : cross ℓ i j
    · have ij : i < j := by unfold cross at c; omega
      have gap := space hm d ij
      refine ((Laurent.pz_fil _).mul ((ha i j).mul (Laurent.pz_fil _))).weaken ?_
      simp only [Pi.neg_apply]
      omega
    · rw [r c, zero_mul, mul_zero]; exact Laurent.zero_fil _
  change Bound 0 (g⁻¹ * (r.bump * g))
  constructor
  · simpa [Rect.bump_val, add_mul, mul_add] using Size.one.add h
  · rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    rw [Units.val_mul, Units.val_mul, Rect.bump_inv_val, sub_mul, mul_sub]
    simpa using Size.one.sub h

end Target
end OAI.NumberTheory.Langlands.LatticeModifications.ADLV

/-! ## Bounded connectivity -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

namespace Target

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {V k : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]

/-- First `ℓ` rows clean. -/
def Clear (ℓ : ℕ) (g : GroupMat n p k) : Prop :=
  ∀ i j, i.val < ℓ → i ≠ j → g.val i j = 0

lemma Clear.trim {ℓ} {g : GroupMat n p k} (c : Clear ℓ g) (u : Upper g) :
    Clear (ℓ+1) (u.trim (ℓ+1)) := by
  intro i j h ne
  rw [Upper.trim_val, slit_apply]
  split
  · rfl
  · rename_i e
    by_cases hi : i.val < ℓ
    · exact c i j hi ne
    · exact u.below (by unfold cross at e; omega)

lemma Clear.tor {g : GroupMat n p k} (c : Clear n g) : ∃ u, g = ADLV.tor u := by
  have e : g.val = Matrix.diagonal (fun i => g.val i i) := by
    ext i j
    by_cases i=j
    · subst j; simp
    · simpa [*] using c i j i.isLt ‹_›
  have h (i) : g.val i i * (g⁻¹).val i i = 1 := by
    have prod : Matrix.diagonal (fun j => g.val j j) * (g⁻¹).val = 1 := by rw [← e]; simp
    simpa [Matrix.diagonal_mul] using congrArg (fun A : Mat n p k => A i i) prod
  exact ⟨fun i => ⟨_, _, h i, (mul_comm _ _).trans (h i)⟩, Units.ext e⟩

lemma Clear.integral {g : GroupMat n p k} (c : Clear n g) :
    ∃ a : Vec n, Bound 0 (g⁻¹ * diag p k a) := by
  obtain ⟨u, rfl⟩ := c.tor
  choose a ha using fun i => Laurent.exists_ord_eq (u i).ne_zero
  refine ⟨a, ?_, ?_⟩
  · rw [tor_inv, Units.val_mul, tor_val, diag_val, Matrix.diagonal_mul_diagonal, size_diagonal]
    intro i
    simp [← Laurent.le_ord_iff, Laurent.ord_mul, Laurent.ord_inv_of_ord (ha i)]
  · rw [mul_inv_rev, inv_inv, ← diag_neg, Units.val_mul, diag_val, tor_val,
      Matrix.diagonal_mul_diagonal, size_diagonal]
    intro i
    simp [← Laurent.le_ord_iff, Laurent.ord_mul, ha]

lemma light_base {D : Diagram V} {m : ℤ} {A : V → Vec n}
    (g : Good D m (chain p k A)) : Light D (n*m) A where
  step := g.advance
  bound v := by
    have : ∀ i, |A v i| ≤ m := bound_diag.mp (g.bound v)
    simpa [mass] using Finset.sum_le_sum (s := Finset.univ) fun i _ => this i

def cost (n : ℕ) (m : ℤ) (ℓ : ℕ) : ℤ :=
  5 * budget n m + 2 + 2*m * ((n:ℤ)-ℓ)

variable [NeZero n] {m : ℤ}

lemma le_budget (hm : 0 ≤ m) : m ≤ budget n m :=
  (m_le hm).trans (nm_le_budget hm)

lemma le_cost (hm : 0 ≤ m) {ℓ : ℕ} (hl : ℓ ≤ n) : m ≤ cost n m ℓ := by
  have h := le_budget (n := n) hm
  unfold cost
  have : 0 ≤ 2*m * ((n:ℤ)-ℓ) := mul_nonneg (by omega) (by omega)
  omega

variable {D : Diagram V} {R : Type}
variable [CommRing R] [PerfectRing R p] [ZeroCast R p] [IsDomain R]
variable [Fintype V]

lemma base (d : D.Sound) (w : Window k R) (hm : 0 ≤ m)
    {x : Frames n p V k} (g : Good D m x)
    {e : V → ℤ} (deg : ∀ v, degree (x v) = e v)
    (c : ∀ v, Clear n (x v)) :
    Reach D w (cost n m n) x (chain p k (fun v => aim n m (e v))) := by
  choose A ha using fun v => (c v).integral
  have t : Reach D w m x (chain p k A) := .gauge g ha
  refine (t.mono (le_cost hm le_rfl)).trans ?_
  have light := light_base t.endpoints.2.1
  have tot v : total (A v) = e v :=
    (degree_diag (p := p) (R := k) _).symm.trans ((t.endpoints.2.2 v).symm.trans (deg v))

  have bd v : |e v| ≤ n*m := by rw [← tot]; exact (abs_total_le _).trans (light.bound v)
  have aimt v : total (aim n m (e v)) = e v := aim_total (abs_le.mp (bd v)).2
  rw [cost, sub_self, mul_zero, add_zero]
  refine Descent.connect d (hm.trans (le_budget hm)) w
    ⟨light.step, fun v => (light.bound v).trans (nm_le_budget hm)⟩
    ⟨fun v => ?_, fun v => mass_aim hm (bd v)⟩ (fun v => (tot v).trans (aimt v).symm)
  have df := (light.step v).diff
  rw [tot, tot] at df
  exact ⟨fun _ => aim_mono _ _ (by omega), fun _ => aim_mono _ _ (by omega),
    by rw [aimt, aimt]; exact df⟩

variable [IsAlgClosed k]

lemma split (d : D.Sound) (w : Window k R) (hm : 0 ≤ m)
    {x : Frames n p V k} (g : Good D m x)
    {e : V → ℤ} (deg : ∀ v, degree (x v) = e v)
    (u : ∀ v, Upper (x v)) {ℓ} (hl : ℓ ≤ n) (c : ∀ v, Clear ℓ (x v)) :
    Reach D w (cost n m ℓ) x (chain p k (fun v => aim n m (e v))) := by
  induction hl using Nat.decreasingInduction generalizing x with
  | self => exact base d w hm g deg c
  | @of_succ ℓ hl ih =>
    rw [show cost n m ℓ = 2*m + cost n m (ℓ+1) by unfold cost; push_cast; ring]
    exact restore w d hm (le_cost hm hl) g u (ℓ+1)
      (fun v => fixed hm _) (ih (g.trim u _) (by simpa [degree_trim])
        (fun v => (u v).trim_upper _) (fun v => (c v).trim _))

lemma normalize (d : D.Sound) (w : Window k R) (hm : 0 ≤ m)
    {x : Frames n p V k} (g : Good D m x)
    {e : V → ℤ} (deg : ∀ v, degree (x v) = e v) :
    Reach D w (cost n m 0) x (chain p k (fun v => aim n m (e v))) := by
  choose y b u using fun v => Eliminate.triangular (x v)
  have t : Reach D w m x y := .gauge g b
  exact (t.mono (le_cost hm (Nat.zero_le _))).trans
    (split d w hm t.endpoints.2.1
      (fun v => (t.endpoints.2.2 v).symm.trans (deg v))
      u (Nat.zero_le _) (fun _ _ _ lt => by omega))

end Target

public theorem connectivity : Connectivity := by
  constructor
  intro n _ m
  have hm := le_max_left 0 m
  have ml := le_max_right 0 m
  refine ⟨Target.cost n (max 0 m) 0, ml.trans (Target.le_cost hm (Nat.zero_le _)), ?_⟩
  intro p _ V _ D d k R _ _ _ _ _ _ _ _ w x y hx hy eq
  let := Fintype.ofFinite V
  exact (Target.normalize d w hm (hx.mono ml) eq).trans
    (Target.normalize d w hm (hy.mono ml) fun _ => rfl).symm

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
