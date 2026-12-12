module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Orders
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Cones

/-!
# Realize a monomial order in bounded degrees with bounded weights
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

universe u
variable {σ : Type u}

namespace Weight

open _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Bound

def larger : Bound := arg * arg + arg * arg + arg + 1

def cost : ℕ → Bound
  | 0 => 0
  | n+1 =>
    let w := larger * (cost n).comp larger
    w + w * arg + 1

/-- The elimination-crossing arithmetic: a lower constraint fails at z,
an upper constraint fails at z+1. -/
private theorem cross {a b c d z k n L : ℕ}
    (h : n*a+k*c < n*b+k*d) (hs : k*n < L)
    (hl : L*b + z*k ≤ L*a) (hu : L*d ≤ L*c + (z+1)*n) :
    False := by
  have h₁ := Nat.mul_le_mul_left n hl
  have h₂ := Nat.mul_le_mul_left k hu
  have h₃ := Nat.mul_le_mul_left L h
  rw [Nat.succ_eq_add_one] at h₃
  ring_nf at hs h₁ h₂ h₃
  omega

variable {S : Finset σ} {m : MonOrd σ} {i : σ} {D : ℕ}
abbrev W (σ : Type*) := (σ →₀ ℕ) →+ ℕ

structure Test (m : MonOrd σ) (S : Finset σ) (D : ℕ) (a b : σ →₀ ℕ) : Prop where
  da : a.degree ≤ D
  db : b.degree ≤ D
  off : ∀ j ∉ S, a j = b j
  lt : a ≺[m] b

theorem combine [DecidableEq σ] {a b c d} {k n : ℕ}
    (t : Test m (insert i S) D a b)
    (u : Test m (insert i S) D c d)
    (hk : b i = a i + k) (hn : c i = d i + n)
    (hk0 : k ≠ 0) (hn0 : n ≠ 0) :
    Test m S (larger D) (n • a + k • c) (n • b + k • d) ∧
    k*n < larger D := by
  change Test m S (D*D+D*D+D+1) _ _ ∧ _ < D*D+D*D+D+1
  have kd : k ≤ D := le_trans (by omega) ((Finsupp.le_degree i b).trans t.db)
  have nd : n ≤ D := le_trans (by omega) ((Finsupp.le_degree i c).trans u.da)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, (Nat.mul_le_mul kd nd).trans_lt (by omega)⟩
  · rw [map_add, map_nsmul, map_nsmul]
    simpa using (Nat.add_le_add (Nat.mul_le_mul nd t.da) (Nat.mul_le_mul kd u.da)).trans
      (by omega : _ ≤ D*D+D*D+D+1)

  · rw [map_add, map_nsmul, map_nsmul]
    simpa using (Nat.add_le_add (Nat.mul_le_mul nd t.db) (Nat.mul_le_mul kd u.db)).trans
      (by omega : _ ≤ D*D+D*D+D+1)
  · intro j hj
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases he : j = i
    · subst j; rw [hk, hn]; ring
    have hj' : j ∉ insert i S := by simp [he, hj]
    rw [t.off j hj', u.off j hj']
  · rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul]
    exact add_lt_add (nsmul_lt_nsmul_right hn0 t.lt) (nsmul_lt_nsmul_right hk0 u.lt)

structure Works (m : MonOrd σ) (S : Finset σ) (D H : ℕ) (w : W σ) : Prop where
  mono : ∀ {a b}, Test m S D a b → w a < w b
  bound (a) : w a ≤ H * a.degree
  off : ∀ i ∉ S, w (Finsupp.single i 1) = 0

theorem Works.empty (m : MonOrd σ) (D H : ℕ) : Works m ∅ D H 0 where
  mono := by
    intro a b t
    obtain rfl : a = b := Finsupp.ext (fun i => t.off i (by simp))
    exact (lt_irrefl _ t.lt).elim
  bound := by simp
  off := by simp

variable {w : W σ} {H : ℕ}

theorem lower [DecidableEq σ] (wd : Works m S (larger D) H w) (hi : i ∉ S)
    (hD : 1 ≤ D) :
    let L := larger D
    ∃ z ≤ L*H*D,
      (∀ a b k, Test m (insert i S) D a b → b i = a i + k → k ≠ 0 →
        L*w a < L*w b + (z+1)*k) ∧
      ∃ a b k, Test m (insert i S) D a b ∧ b i = a i + k ∧ k ≠ 0 ∧
        L*w b + z*k ≤ L*w a := by
  intro L
  let bad := {z | ∃ a b k, Test m (insert i S) D a b ∧ b i = a i + k ∧ k ≠ 0 ∧
        L*w b + z*k ≤ L*w a}
  have h0 : 0 ∈ bad := by
    refine ⟨0, Finsupp.single i 1, 1, ⟨by simp, by simpa, ?_, m.toSyn_strictMono ?_⟩,
      by simp, by decide, by simp [wd.off i hi]⟩
    · intro j hj
      have : i ≠ j := by rintro rfl; simp at hj
      simp [this]
    · exact lt_of_le_of_ne (by simp) (Ne.symm (by simp))
  have up : L*H*D ∈ upperBounds bad := by
    rintro z ⟨a, b, k, t, -, hk, h⟩
    calc
      z ≤ z*k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk)
      _ ≤ L*w a := le_trans le_add_self h

      _ ≤ L*H*D := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ ((wd.bound a).trans (Nat.mul_le_mul_left _ t.da))
  have hz := Nat.sSup_mem (⟨0, h0⟩ : bad.Nonempty) ⟨_, up⟩
  refine ⟨_, up hz, fun a b k t h hk => ?_, hz⟩
  exact lt_of_not_ge fun hn =>
    Nat.not_succ_le_self _ (le_csSup ⟨_, up⟩ ⟨a, b, k, t, h, hk, hn⟩)

theorem Works.step [DecidableEq σ] (wd : Works m S (larger D) H w) (hi : i ∉ S)
    (hD : 1 ≤ D) :
    let L := larger D
    ∃ w', Works m (insert i S) D (L*H+L*H*D+1) w' := by
  intro L
  have dl : D ≤ L := by show D ≤ D*D+D*D+D+1; omega
  obtain ⟨z, hz, hlo, a, b, k, t, hk, hk0, low⟩ := lower wd hi hD
  let w' : W σ := L • w + (z+1) • Finsupp.applyAddHom i
  have eq (c) : w' c = L*w c + (z+1)*c i := rfl
  refine ⟨w', ?_, ?_, ?_⟩
  · intro c d u
    rw [eq, eq]
    rcases lt_trichotomy (c i) (d i) with h | h | h
    · obtain ⟨n, hn⟩ := exists_add_of_le h.le
      rw [hn, Nat.mul_add, add_comm ((z+1)*c i), ← add_assoc]
      exact Nat.add_lt_add_right (hlo c d n u hn (by omega)) _

    · rw [h]
      refine Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (wd.mono
        ⟨u.da.trans dl, u.db.trans dl, ?_, u.lt⟩) (hD.trans dl)) _
      intro j hj
      by_cases he : j = i
      · subst j; exact h
      exact u.off j (by simp [he, hj])
    · obtain ⟨n, hn⟩ := exists_add_of_le h.le
      rw [hn, Nat.mul_add, add_comm ((z+1)*d i), ← add_assoc]
      refine Nat.add_lt_add_right (lt_of_not_ge (fun hup => ?_)) _
      obtain ⟨ht, hs⟩ := combine t u hk hn hk0 (by omega)
      exact cross (by simpa using wd.mono ht) hs low hup
  · intro c
    rw [eq, add_assoc (L*H), add_mul (L*H), Nat.mul_assoc L H c.degree]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (wd.bound _))
      (Nat.mul_le_mul (Nat.add_le_add_right hz _) (Finsupp.le_degree ..))
  · intro j hj
    simp only [Finset.mem_insert, not_or] at hj
    simp [eq, wd.off _ hj.2, hj.1]

theorem build (m : MonOrd σ) {n} (hn : S.card ≤ n) (hD : 1 ≤ D) :
    ∃ w : W σ, Works m S D (cost n D) w := by
  classical
  induction S using Finset.induction generalizing n D with
  | empty => exact ⟨_, .empty ..⟩
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [cost]
      obtain ⟨w, hw⟩ := ih (D := larger D) (Nat.le_of_succ_le_succ hn)
        (by show 1 ≤ D*D+D*D+D+1; omega)
      exact hw.step hi hD

structure Realizes (m : MonOrd σ) (D H : ℕ) (w : W σ) : Prop where
  pos (a) : a.degree ≤ w a
  bound (a) : w a ≤ H*a.degree
  lt : ∀ {a b : σ →₀ ℕ}, a.degree ≤ D → b.degree ≤ D → a ≺[m] b → w a < w b

theorem realize (m : MonOrd σ) [Finite σ] {n}
    (hn : Nat.card σ ≤ n) (hD : 1 ≤ D) :
    ∃ w : W σ, Realizes m D (cost n D) w := by
  let := Fintype.ofFinite σ
  obtain ⟨w, hw⟩ := build m (S := Finset.univ) (n := n)
    (by simpa [Nat.card_eq_fintype_card] using hn) hD

  have lt {a b : σ →₀ ℕ} (ha : a.degree ≤ D) (hb : b.degree ≤ D) (h : a ≺[m] b) :
      w a < w b := hw.mono ⟨ha, hb, by simp, h⟩
  refine ⟨w, ?_, hw.bound, lt⟩
  intro a
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add]; exact Nat.add_le_add ha hb
  | single i k =>
    have ht : 0 < w (.single i 1) := by
      rw [← map_zero w]
      exact lt (by simp) (by simpa) (m.toSyn_strictMono (lt_of_le_of_ne (by simp)
        (Ne.symm (by simp))))
    rw [Finsupp.degree_single,
      show Finsupp.single i k = k • Finsupp.single i 1 by rw [Finsupp.smul_single];simp,
      map_nsmul, smul_eq_mul]
    exact Nat.le_mul_of_pos_right k ht

variable {K : Type*} [Field K]

theorem Realizes.same (h : Realizes m D H w) {p : MvPolynomial σ K}
    (hp : p.totalDegree ≤ D) :
    (weighted w m).degree p = m.degree p := by
  by_cases hn : p = 0
  · simp [hn]
  refine m.toSyn.injective (le_antisymm
    (m.le_degree ((weighted w m).degree_mem_support hn)) (le_of_not_gt ?_))
  intro he
  exact not_le_of_gt (h.lt ((degree_le_totalDegree ..).trans hp)
      ((degree_le_totalDegree ..).trans hp) he)
    (weight_le _ _ ((weighted w m).le_degree (m.degree_mem_support hn)))

theorem Realizes.controls (h : Realizes m D H w) {p q : MvPolynomial σ K}
    (le : (weighted w m).degree p ≼[weighted w m] (weighted w m).degree q) :
    p.totalDegree ≤ H*q.totalDegree := by
  refine Finset.sup_le fun e he => (h.pos e).trans ?_
  exact (weight_le _ _ (((weighted w m).le_degree he).trans le)).trans
    ((h.bound _).trans (Nat.mul_le_mul_left _ (degree_le_totalDegree ..)))

theorem Realizes.divides (h : Realizes m D H w) {I : Ideal (MvPolynomial σ K)} {G}
    (g : IsGB m I G) (small : ∀ q ∈ G, q.totalDegree ≤ D)
    (p : MvPolynomial σ K) :
    (nf m I p).totalDegree ≤ (H+1)*p.totalDegree ∧
      p - nf m I p ∈ restrictTotalDegree σ K (H*p.totalDegree) *
        Submodule.span K (G : Set (MvPolynomial σ K)) := by
  obtain ⟨f, r, eq, deg, std⟩ := (weighted w m).div
    (b := fun q : G => (q : MvPolynomial σ K)) (fun q =>
      isUnit_iff_ne_zero.mpr (mt MonomialOrder.leadingCoeff_eq_zero_iff.mp (g.ne q.property))) p
  have nfeq : nf m I p = r := by
    rw [nf_eq]
    refine ⟨by rw [eq, add_sub_cancel_right]; exact lcomb_mem (fun q => g.mem q.property) f, ?_⟩
    intro e he
    refine g.standard_iff.mpr (fun q hq => ?_)
    rw [← h.same (small q hq)]
    exact std _ he ⟨q, hq⟩

  rw [nfeq]
  have sub := sub_eq_iff_eq_add.mpr eq
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at sub
  constructor
  · have : (p-r).totalDegree ≤ H*p.totalDegree := by
      rw [← mem_restrictTotalDegree, sub]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [mem_restrictTotalDegree, smul_eq_mul, mul_comm]
      exact h.controls (deg q)
    calc
      _ = (p-(p-r)).totalDegree := by rw [sub_sub_cancel]
      _ ≤ _ := (totalDegree_sub ..).trans
        (max_le (Nat.le_mul_of_pos_left _ (by omega)) (this.trans
          (Nat.mul_le_mul_right _ (by omega))))
  · rw [sub]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [smul_eq_mul]
    refine Submodule.mul_mem_mul ?_ (Submodule.subset_span q.property)
    rw [mem_restrictTotalDegree]
    apply h.controls
    apply le_trans _ (deg q)
    rw [(weighted w m).degree_mul (g.ne q.property) (Finsupp.mem_support_iff.mp hq)]
    exact (weighted w m).toSyn_monotone le_add_self

end Weight
end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
