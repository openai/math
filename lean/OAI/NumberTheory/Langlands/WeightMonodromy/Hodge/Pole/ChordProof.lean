module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Chords
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Descend
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.MatchTop

/-!
# Producing chords

W by the natural fault at all lengths. E by the projector at
length one; for the anchor, use the shifted integral spectra
on higher jets.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.Sen.CC Module Module.End Matrix

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {d : Type}
  (D : Dynamics p d)

local notation "S" => Jet D.K
local notation "V" J:max => d → S J
local notation "t" => Jet.t D.K
local notation "Q" => ℚ_[p]

lemma one_kernel [Nontrivial (S 1)] {J : ℕ} (h : 1 ≤ J) {x : V J}
    (hx : down D h x = 0) : ∃ y, x = t J • y := by
  have shape (z : S J) : ∃ (a : D.K) (w : S J), z = algebraMap _ _ a + t J * w := by
    have hz : z ∈ Algebra.adjoin D.K {t J} := by rw [Jet.adjoin_t]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨0, 1, by simp⟩
    | algebraMap a => exact ⟨a, 0, by simp⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨a,u,rfl⟩ := ih
      obtain ⟨b,v,rfl⟩ := jh
      exact ⟨a+b, u+v, by rw [map_add]; ring⟩
    | mul z z' _ _ ih jh =>
      obtain ⟨a,u,rfl⟩ := ih
      obtain ⟨b,v,hv⟩ := jh
      exact ⟨a*b, algebraMap _ _ a * v + u * z', by rw [map_mul, hv]; ring⟩
  choose a w he using fun j => shape (x j)
  refine ⟨w, funext fun j => ?_⟩
  have h0 : Jet.res D.K h (x j) = 0 := congrFun hx j
  have ht : t 1 = 0 := by simpa using Jet.t_pow D.K 1
  rw [he, map_add, map_mul, Jet.res_t, ht, zero_mul, add_zero, AlgHom.commutes,
    map_eq_zero] at h0
  rw [he, h0, map_zero, zero_add]
  rfl

lemma on_eigen (hs : D.Semisimple) {J : ℕ} {f g : End Q (V J)}
    (h : ∀ (i : ℤ) x, op D J x = (i : Q) • x → f x = g x) :
    f = g := by
  have hle : ⊤ ≤ LinearMap.ker (f-g) := by
    rw [← (spanned D J).mpr (hs J)]
    exact iSup_le fun i x hx =>
      LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i x (mem_eigenspace_iff.mp hx)))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hle))

lemma raise {J : ℕ} (s : ℕ) {i : Q} {x} (hx : op D J x = i • x) :
    op D J (t J ^ s • x) = (i + s) • t J ^ s • x := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    rw [pow_succ', mul_smul]
    have h := left_t D J (t J ^ s • x)
    rw [ih, map_smul _ (i + s)] at h
    rw [Nat.cast_succ, ← add_assoc, add_smul, one_smul]
    exact h

def spec : Set ℤ :=
  {i | (op D 1).eigenspace i ≠ ⊥}

omit [PeriodRings] in
lemma choose_int_zero (n : ℕ) (i : ℤ) (hp : 0 ≤ i) (hlt : i < n) :
    Ring.choose (i : Q) n = 0 := by
  lift i to ℕ using hp
  rw [Int.cast_natCast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

lemma anchor [Nontrivial (S 1)] (hs : D.Semisimple) (l n N : ℕ) (hn : n < N)
    (hb : ∀ i ∈ spec D, 0 ≤ i+l ∧ i+l ≤ n) :
    wave (op D (N-n)) (newton l) N = 0 := by
  let J := N-n
  let A := op D J
  let f := wave A (newton l) N
  have hJ : 1 ≤ J := by unfold J; omega
  suffices ∀ s ≤ J, ∀ x, f (t J ^ s • x) = 0 from
    LinearMap.ext fun x => by
      change f x = 0
      simpa using this 0 (Nat.zero_le _) x
  intro s hs'
  induction hs' using Nat.decreasingInduction with
  | self => simp [Jet.t_pow]
  | of_succ s hs' ih =>
    suffices f * left D J (t J ^ s) = 0 from fun x => LinearMap.congr_fun this x
    apply on_eigen D hs
    intro i x hx
    change wave A _ N (t J ^ s • x) = 0
    by_cases he : down D hJ x = 0
    · obtain ⟨y,rfl⟩ := one_kernel D hJ he
      rw [← mul_smul, ← pow_succ]
      exact ih y
    have hi : i ∈ spec D :=
      (Submodule.ne_bot_iff _).mpr ⟨_, mem_eigenspace_iff.mpr (by rw [down_op, hx, map_smul]), he⟩
    have hlo := hb i hi
    change op D J x = _ at hx
    rw [wave_eigen _ _ _ (raise D s hx), aeval_newton,
      show (i : Q) + s + l = ((i+s+l : ℤ) : Q) by simp,
      choose_int_zero N (i+s+l) (by omega) (by unfold J at hs'; omega), zero_smul]

omit [PeriodRings] in
lemma choose_neg_one (n : ℕ) : Ring.choose (-1 : Q) n = (-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Ring.choose_succ_succ (-1 : Q) n
    rw [neg_add_cancel, Ring.choose_zero_pos _ (Nat.succ_pos n), ih] at h
    rw [pow_succ, mul_neg_one, eq_neg_iff_add_eq_zero, add_comm, ← h]

lemma edge_value (l n : ℕ) (hl : 0 < l) (he : Even n)
    (hb : ∀ i ∈ spec D, 0 ≤ i+l ∧ i+l ≤ n)
    (i : ℤ) (x) (hx : op D 1 x = (i : Q) • x) :
    wave (op D 1) (newton (l-1)) n x = if i = -(l : ℤ) then x else 0 := by
  rcases eq_or_ne x 0 with rfl | hx'
  · simp
  have hi := hb i ((Submodule.ne_bot_iff _).mpr ⟨_, mem_eigenspace_iff.mpr hx, hx'⟩)
  rw [wave_eigen _ _ _ hx, aeval_newton,
    show (i : Q) + ((l-1:ℕ) : Q) = ((i+l-1 : ℤ) : Q) by simp [Nat.cast_sub hl, add_sub_assoc]]
  split_ifs with h
  · rw [h, neg_add_cancel, zero_sub, Int.cast_neg, Int.cast_one, choose_neg_one,
      he.neg_one_pow, one_smul]
  · rw [choose_int_zero _ _ (by omega) (by omega), zero_smul]

omit [PeriodRings] in
lemma low_newton (l : ℕ) : Low (newton (K := Q) l) l :=
  ⟨by simp [newton], fun i hi => by simp [newton, Nat.choose_eq_zero_of_lt hi]⟩

variable [Fintype d]

lemma edge_mat (n r : ℕ) :
    ∃ R : Matrix d d (S 1), ∀ x,
      R *ᵥ x = wave (op D 1) (newton r) n x := by
  refine exists_mat D _ _ (fun _ => wave_natural _ _ _ _ (left_base D 1 _) n) ?_
  have h : t 1 = 0 := by simpa using Jet.t_pow D.K 1
  simp [h, left]

lemma fault_mat (J : ℕ) :
    ∃ R : Matrix d d (S J), ∀ x, R *ᵥ x = fault (op D J) x := by
  refine exists_mat D _ _ (fun _ => fault_natural _ _ _ (left_base D J _)) ?_
  exact fault_shift _ _ _ 1 (by simpa using left_t D J)

lemma range_of_failure (hf : ¬ D.Nonneg) :
    ∃ l M : ℕ, 0 < l ∧ l ≤ M ∧ -(l : ℤ) ∈ spec D ∧
      ∀ n : ℕ, M ≤ n → ∀ i ∈ spec D, 0 ≤ i+l ∧ i+l ≤ n := by
  unfold Dynamics.Nonneg at hf
  push Not at hf
  obtain ⟨j,hj,hne⟩ := hf
  have hj' : j ∈ spec D := by
    change (op D 1).eigenspace _ ≠ ⊥
    rwa [eig, ne_eq, Submodule.restrictScalars_eq_bot_iff]
  have hs : (spec D).Finite := intEigen_finite (op D 1)
  let m := sInf (spec D)
  have hm : m < 0 := (csInf_le hs.bddBelow hj').trans_lt hj
  let l := (-m).toNat
  have hi : -(l : ℤ) = m := by dsimp [l]; omega
  obtain ⟨b,hb⟩ := hs.bddAbove
  refine ⟨l, l + b.toNat, by omega, by omega,
    hi.symm ▸ Int.csInf_mem ⟨_,hj'⟩ hs.bddBelow, ?_⟩
  intro n hn i h
  have lo : m ≤ i := csInf_le hs.bddBelow h
  have up := hb h
  omega

lemma rank_bound (J : ℕ) :
    finrank Q (V J) + J ≤ (finrank Q D.K * Fintype.card d + 1)*J := by
  rw [← finrank_mul_finrank Q D.K, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, add_mul, one_mul, mul_assoc]
  gcongr
  exact Jet.finrank_le _ _

public theorem chords [DecidableEq d] : Chords D where
  w hf := by
    obtain ⟨M,hM⟩ := not_forall.mp hf
    have hn : fault (op D M) ≠ 0 :=
      fun h => hM ((spanned D M).mp (iSup_eigen_of_fault _ h))
    refine ⟨M, finrank Q D.K * Fintype.card d + 1, by omega, ?_⟩
    intro J N n h hpos hb
    have hN := (rank_bound D J).trans hb
    obtain ⟨R,hR⟩ := fault_mat D J
    obtain ⟨qa,a₀,a₁,a₂⟩ := match_top (op D J) N J hpos hN 0 n
    obtain ⟨qb,b₀,b₁,b₂⟩ := match_top (op D J) N J hpos hN 1 n
    refine ⟨qa,qb,R,⟨a₀,a₁⟩,⟨b₀,b₁⟩,
      chord_of_top _ _ _ (by simp [a₂]),
      chord_of_top _ _ _ (fun x => by rw [b₂, one_smul, End.mul_apply, hR]),
      survives D h R _ hn (fun x => ?_)⟩
    rw [hR]
    exact fault_natural _ _ _ (down_op D h) _
  e hs hf := by
    obtain ⟨l,M,hl,hM,hmin,hb⟩ := range_of_failure D hf
    obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp hmin
    have : Nontrivial (S 1) := by
      cases subsingleton_or_nontrivial (S 1)
      · exact (hx' (Subsingleton.elim ..)).elim
      assumption
    let N := M+M
    let f := wave (op D 1) (newton (l-1)) N
    have he := edge_value D l N hl ⟨M,rfl⟩ (hb N (by unfold N; omega))
    have hn : f ≠ 0 := by
      have hfx : f x = x := (he _ x (mem_eigenspace_iff.mp hx)).trans (ite_eq_left rfl)
      intro hz
      rw [hz, LinearMap.zero_apply] at hfx
      exact hx' hfx.symm
    obtain ⟨R,hR⟩ := edge_mat D N (l-1)
    refine ⟨l,M,hl,hM,_,_,R,low_newton _, low_newton _, survives D _ R _ hn ?_, ?_⟩
    · intro y
      rw [hR]
      exact wave_natural _ _ _ _ (down_op D le_rfl) _ _
    intro n hlo heven
    have hed : wave (op D 1) (newton (l-1)) n = f :=
      on_eigen D hs fun i y hy =>
        (edge_value D l n hl heven (hb n hlo) i y hy).trans (he i y hy).symm
    constructor
    · refine chord_of_top _ _ _ fun y => ?_
      have hz : wave (op D 1) (spike n) n = 1 := by rw [wave, rad_spike, map_one]
      rw [hed, hz, End.one_apply]
      exact (hR y).symm
    · intro N' hN'
      exact chord_of_top _ _ _ (by simp [anchor D hs l n N' hN' (hb n hlo)])

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
