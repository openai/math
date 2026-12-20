module

public import OAI.NumberTheory.ShaFiniteness.Arch.Frame

/-!
# Eligibility and height of test operators
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits EC NSA Pas

namespace OAI.NumberTheory.ShaFiniteness

open Arch Jets

variable {E : Geo} {u : Param} {D : ActData E u}

namespace Arch.Frame

variable {d : ℕ} (J : ArchKit D.arena) {j k : ℕˢ}

@[internal] private def sane {A : Obj.{0}} [HIdx A] {K : Type} [Field K]
    (M : HMatrix A A K) (x : ℝˢ) : Prop :=
  ★ᵢ[A](M.rank = Fintype.card A ∧ (∀ i j, IsIntegral ℤ (M i j)) ∧
    ∀ i j (v : OAI.NumberTheory.RankCircuits.Arch K), ‖v (M i j)‖ ≤ Real.exp x)

private lemma valid_of_matrix {F : Frame D d} {A : Obj.{0}} [HIdx A]
    (p : HP D.S A) (M : HMatrix A A D.K)
    (e : F.raw = Op.inflate p (Op.ofMatrix M)) {c : ℝ} (hc : 0 ≤ c)
    (h : sane M (D.n * std c)) :
    F.Valid c := by
  constructor
  · exact hc
  · rw [e]
    apply Op.inflate_isUnit
    rw [Op.isUnit_ofMatrix, isUnit_iff_exists]
    standardize with h
    rw [← isUnit_iff_exists, Matrix.isUnit_iff_rank_card, Nat.card_eq_fintype_card]
    exact h.1
  · simp [e]
  · rw [e, Op.inflate_integral]
    standardize with h
    intro i j g
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single]
    classical
    rw [Finsupp.single_apply]
    split
    · exact h.2.1 ..
    · exact isIntegral_zero
  · rw [e, Op.inflate_bdd]
    standardize with h
    intro i j g v
    classical
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · exact h.2.2 ..
    · simpa using (Real.exp_nonneg _)

variable [NeZero d] {a b : ℝ}

lemma tor_valid (p : HP D.S (HCoord d j)) (hd : d ∣ u.D) (hj : Sized D.n j a) (t : u.Γ) :
    (tor J p t).Valid (2 * a * u.L^2) := by
  have ha := hj.pos
  refine valid_of_matrix p ★(J.tor d j t) rfl (by positivity) ?_
  have h := hj.dyadic
  have hb := hj.upper
  standardize with h hb
  have hg := J.tor_good d j hd h t
  refine ⟨hg.rank, hg.integral, fun i j v => (hg.bound i j v).trans ?_⟩
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (by apply le_of_eq; ring)

lemma formal_valid (p : HP D.S (HCoord d j ×ᵢ HFin k)) (hd : d ∣ u.D)
    (hj : Sized D.n j a) (hk : Sized D.n k b) :
    (formal J p).Valid (2 * (a + b) * u.L^2) := by
  have ha := hj.pos
  have hb := hk.pos
  refine valid_of_matrix p ★(J.formal d j k) rfl (by positivity) ?_
  have h := hj.dyadic
  have h₁ := hj.upper
  have h₂ := hk.upper
  standardize with h h₁ h₂
  have hg := J.formal_good d j hd h k
  refine ⟨hg.rank, hg.integral, fun x y v => (hg.bound x y v).trans (Real.exp_le_exp.mpr ?_)⟩
  refine (mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity)).trans
    (add_le_add h₁ (le_trans (by exact_mod_cast y.2.isLt.le) h₂))) (sq_nonneg _)).trans ?_
  apply le_of_eq; ring

lemma formal_band (p : HP D.S (HCoord d j ×ᵢ HFin k)) (hd : d ∣ u.D)
    (hj : PowTwo j) (x y : D.S) (g : Hy Gate)
    (h : (formal J p).raw.coeff x y g ≠ 0) :
    let f := hpSub p hpSnd
    hval (f x) ≤ hval (f y) ∧
    Op.archBdd ((formal J p).raw.coeff x y g)
      (((j : ℝˢ) + hval (f y) - hval (f x)) * std (u.L^2)) := by
  dsimp only [formal] at h ⊢
  rw [Op.coeff_inflate, ArchKit.formalOp, Op.coeff_ofMatrix] at h ⊢
  split_ifs at h ⊢ <;> try exact (h rfl).elim
  standardize with hj h
  have hg := J.formal_good d j hd hj k
  refine ⟨le_of_not_gt ?_, hg.bound (p.get x) (p.get y)⟩
  exact fun hlt => h (hg.tri _ _ hlt)

end Arch.Frame

namespace Jets.Workshop

variable {s : ℝ} (W : Workshop D s) (J : ArchKit D.arena)

def frameF (t : u.Γ) : Frame D (u.lvl none) := Frame.tor J (W.station none) t

def frameO (i : Fin u.cap) : Frame D (u.lvl (some i)) := Frame.formal J (W.both (some i))

lemma frameF_valid (t : u.Γ) :
    (W.frameF J t).Valid (2 * (s * u.L^5) * u.L^2) :=
  Frame.tor_valid J _ (u.lvl_dvd _) (u.j_sized D.large W.pos none) _

lemma frameO_valid (i : Fin u.cap) :
    (W.frameO J i).Valid (2 * (u.jScale s (some i) + s*u.L^2) * u.L^2) :=
  Frame.formal_valid J _ (u.lvl_dvd _) (u.j_sized D.large W.pos _) (u.k_sized D.large W.pos)

lemma frameO_band (i : Fin u.cap) (x y : D.S) (g : Hy Gate)
    (h : (W.frameO J i).raw.coeff x y g ≠ 0) :
    hval (W.probe x) ≤ hval (W.probe y) ∧
    Op.archBdd ((W.frameO J i).raw.coeff x y g)
      (((u.j D.n s (some i) : ℝˢ) + hval (W.probe y) - hval (W.probe x)) * std (u.L^2)) := by
  have := Frame.formal_band J (W.both (some i)) (u.lvl_dvd _)
    (u.j_sized D.large W.pos _).dyadic x y g h
  rw [show hpSub (W.both (some i)) hpSnd = W.probe from hpPair_snd _] at this
  exact this

variable {M : Type} (l : Layout u M)

section F

variable (β : M → ℤ) (t : u.Γ)

lemma testF_eq :
    W.testF J l β t = (W.frameF J t).test (gates D.arena l (u.lvl_dvd _) β) :=
  Frame.tor_eq ..

lemma testF_good : (W.testF J l β t).Good D.n := by
  rw [testF_eq]; exact (W.frameF_valid J t).test_good _

lemma testF_eligible : Eligible D.n l.safe (W.testF J l β t) := by
  rw [testF_eq]
  exact (W.frameF_valid J t).eligible (fun _ => l.mark_shift _)

lemma testF_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testF J l β t).coeff x y g ≠ 0) : W.probe x = W.probe y :=
  Op.diag_inflate (W.orth_probe none).symm h

lemma testF_tri : Tri W (W.testF J l β t) :=
  fun x y g h => by rw [W.testF_diag J l β t x y g h]

lemma testF_onPool : OnPort W.pool (W.testF J l β t) := by
  rw [testF, station, Op.inflate_subport]
  exact ⟨_, rfl⟩

end F

section O

variable (i : Fin u.cap) (β : M → ℤ)

lemma testO_eq :
    W.testO J l i β = (W.frameO J i).test (gates D.arena l (u.lvl_dvd _) β) :=
  Frame.formal_eq ..

lemma testO_good : (W.testO J l i β).Good D.n := by
  rw [testO_eq]; exact (W.frameO_valid J i).test_good _

lemma testO_eligible : Eligible D.n l.safe (W.testO J l i β) := by
  rw [testO_eq]
  exact (W.frameO_valid J i).eligible (fun _ => l.mark_shift _)

lemma testO_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testO J l i β).coeff x y g ≠ 0) : W.fl x = W.fl y :=
  Op.diag_inflate (W.orth_fl_both i) h

lemma testO_tri : Tri W (W.testO J l i β) := by
  intro x y g h
  rw [testO_eq, Frame.coeff_test] at h
  exact (W.frameO_band J i x y _ h).1

lemma _root_.OAI.NumberTheory.RankCircuits.Pas.hpSub_pair {S A B C : Obj.{0}} (x : HP S A)
    (y : HP A B) (z : HP A C) (h : hpOrth y z) :
    hpSub x (hpPair y z h) = hpPair (hpSub x y) (hpSub x z) (h.inside x) := by
  standardize with h
  refine Port.ext (fun _ => rfl) ?_
  intro s p
  simp [Port.sub_put,Port.pair_put]

lemma both_inside (i : u.Index) : ∃ p, W.both i = hpSub W.port p := by
  refine ⟨hpPair (hpSub hpFst (Pool.port _ _ _ i)) hpSnd (hpFst_orth_snd.sub_left _), ?_⟩
  simp only [hpSub_pair, ← hpSub_assoc]
  rfl

lemma testO_onPort : OnPort W.port (W.testO J l i β) := by
  obtain ⟨p, hp⟩ := W.both_inside (some i)
  rw [testO, hp, Op.inflate_subport]
  exact ⟨_, rfl⟩

end O

end Jets.Workshop
end OAI.NumberTheory.ShaFiniteness
