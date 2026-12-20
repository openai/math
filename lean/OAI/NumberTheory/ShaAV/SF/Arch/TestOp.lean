module

public import OAI.NumberTheory.ShaAV.SF.Arch.Frame
public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Arch.TestOp

/- Modified from ShaFiniteness.Arch.TestOp; see also credits in ShaFiniteness. -/

/-!
# Eligibility and height of test operators
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.ShaFiniteness

open Arch Jets

variable {u : ParamV} {D : ActDataV u}

namespace Arch.FrameV

variable {d : ℕ} (J : ArchKitV D.arena) {j k : ℕˢ}

@[internal] private def sane {A : Obj.{0}} [HIdx A] {K : Type} [Field K]
    (M : HMatrix A A K) (x : ℝˢ) : Prop :=
  ★ᵢ[A](M.rank = Fintype.card A ∧ (∀ i j, IsIntegral ℤ (M i j)) ∧
    ∀ i j (v : OAI.NumberTheory.RankCircuits.Arch K), ‖v (M i j)‖ ≤ Real.exp x)

private lemma valid_of_matrix {F : FrameV D d} {A : Obj.{0}} [HIdx A]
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

lemma tor_valid (p : HP D.S (HCoordV u d j)) (hd : d ∣ u.D) (hlt : d < u.D)
    (hj : Sized D.n j a) (t : u.Γ) :
    (tor J p t).Valid (2 * a * u.L^1000) := by
  have ha := hj.pos
  have hL := u.L_pos
  refine valid_of_matrix p ★(J.tor d j t) rfl (by positivity) ?_
  have h := hj.dyadic_atTop (J.tor_good d hd hlt)
  have hb := hj.upper
  standardize with h hb
  have hg := h t
  refine ⟨hg.rank, hg.integral, fun i j v => (hg.bound i j v).trans ?_⟩
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_right hb (pow_pos hL _).le).trans
  exact (by apply le_of_eq; ring)

lemma formal_valid (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (hd : d = u.D) (axis : Fin u.dim)
    (hj : Sized D.n j a) (hk : Sized D.n k b) :
    (formal J p axis).Valid (2 * (a + b) * u.L^2) := by
  subst d
  have ha := hj.pos
  have hb := hk.pos
  refine valid_of_matrix p ★(J.formal u.D j k axis) rfl (by positivity) ?_
  have h := hj.dyadic_atTop J.formal_good
  have h₁ := hj.upper
  have h₂ := hk.upper
  standardize with h h₁ h₂
  have hg := h k axis
  refine ⟨hg.rank, hg.integral, fun x y v => (hg.bound x y v).trans (Real.exp_le_exp.mpr ?_)⟩
  refine (mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity)).trans
    (add_le_add h₁ (le_trans (by exact_mod_cast y.2.isLt.le) h₂))) (sq_nonneg _)).trans ?_
  apply le_of_eq; ring

lemma formal_band (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (hd : d = u.D) (axis : Fin u.dim)
    (hj : Sized D.n j a) (x y : D.S) (g : Hy Gate)
    (h : (formal J p axis).raw.coeff x y g ≠ 0) :
    let f := hpSub p hpSnd
    hval (f x) ≤ hval (f y) ∧
    Op.archBdd ((formal J p axis).raw.coeff x y g)
      (((j : ℝˢ) + hval (f y) - hval (f x)) * std (u.L^2)) := by
  subst d
  dsimp only [formal] at h ⊢
  rw [Op.coeff_inflate, ArchKitV.formalOp, Op.coeff_ofMatrix] at h ⊢
  split_ifs at h ⊢ <;> try exact (h rfl).elim
  have ht := hj.dyadic_atTop J.formal_good
  standardize with ht h
  have hg := ht k axis
  refine ⟨le_of_not_gt ?_, hg.bound (p.get x) (p.get y)⟩
  exact fun hlt => h (hg.tri _ _ hlt)

end Arch.FrameV

namespace Jets.WorkshopV

variable {s : ℝ} (W : WorkshopV D s) (J : ArchKitV D.arena)

def frameF (t : u.Γ) : FrameV D (u.lvl none) := FrameV.tor J (W.station none) t

def frameO (i : Fin u.cap) (axis : Fin u.dim) : FrameV D (u.lvl (some i)) :=
  FrameV.formal J (W.both (some i)) axis

lemma frameF_valid (t : u.Γ) :
    (W.frameF J t).Valid (2 * (s * u.L^5) * u.L^1000) :=
  FrameV.tor_valid J _ (u.lvl_dvd _) (fek_fitsV u W.pos).1 (u.j_sized D.large W.pos none) _

lemma frameO_valid (i : Fin u.cap) (axis : Fin u.dim) :
    (W.frameO J i axis).Valid (2 * (u.jScale s (some i) + s*u.L^2) * u.L^2) :=
  FrameV.formal_valid J (W.both (some i)) rfl axis
    (u.j_sized D.large W.pos _) (u.k_sized D.large W.pos)

lemma frameO_band (i : Fin u.cap) (axis : Fin u.dim) (x y : D.S) (g : Hy Gate)
    (h : (W.frameO J i axis).raw.coeff x y g ≠ 0) :
    hval (W.probe x) ≤ hval (W.probe y) ∧
    Op.archBdd ((W.frameO J i axis).raw.coeff x y g)
      (((u.j D.n s (some i) : ℝˢ) + hval (W.probe y) - hval (W.probe x)) * std (u.L^2)) := by
  have := FrameV.formal_band J (W.both (some i)) rfl axis
    (u.j_sized D.large W.pos _) x y g h
  rw [show hpSub (W.both (some i)) hpSnd = W.probe from hpPair_snd _] at this
  exact this

variable {M : Type} (l : LayoutV u M)

section F

variable (β : M → ℤ) (t : u.Γ)

lemma testF_eq :
    W.testF J l β t = (W.frameF J t).test (gatesV D.arena l (u.lvl_dvd _) β) :=
  FrameV.tor_eq ..

lemma testF_good : (W.testF J l β t).Good D.n := by
  rw [testF_eq]; exact (W.frameF_valid J t).test_good _

lemma testF_eligible : Eligible D.n l.safe (W.testF J l β t) := by
  rw [testF_eq]
  exact (W.frameF_valid J t).eligible (fun _ => l.mark_shift _)

lemma testF_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testF J l β t).coeff x y g ≠ 0) : W.probe x = W.probe y :=
  Op.diag_inflate (W.orth_probe none).symm h

lemma testF_tri : TriV W (W.testF J l β t) :=
  fun x y g h => by rw [W.testF_diag J l β t x y g h]

lemma testF_onPool : OnPort W.pool (W.testF J l β t) := by
  rw [testF, station, Op.inflate_subport]
  exact ⟨_, rfl⟩

end F

section O

variable (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim)

lemma testO_eq :
    W.testO J l i β axis = (W.frameO J i axis).test (gatesV D.arena l (u.lvl_dvd _) β) :=
  FrameV.formal_eq ..

lemma testO_good : (W.testO J l i β axis).Good D.n := by
  rw [testO_eq]; exact (W.frameO_valid J i axis).test_good _

lemma testO_eligible : Eligible D.n l.safe (W.testO J l i β axis) := by
  rw [testO_eq]
  exact (W.frameO_valid J i axis).eligible (fun _ => l.mark_shift _)

lemma testO_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testO J l i β axis).coeff x y g ≠ 0) : W.fl x = W.fl y :=
  Op.diag_inflate (W.orth_fl_both i) h

lemma testO_tri : TriV W (W.testO J l i β axis) := by
  intro x y g h
  rw [testO_eq, FrameV.coeff_test] at h
  exact (W.frameO_band J i axis x y _ h).1

lemma both_inside (i : u.Index) : ∃ p, W.both i = hpSub W.port p := by
  refine ⟨hpPair (hpSub hpFst (PoolV.port _ _ _ i)) hpSnd (hpFst_orth_snd.sub_left _), ?_⟩
  simp only [hpSub_pair, ← hpSub_assoc]
  rfl

lemma testO_onPort : OnPort W.port (W.testO J l i β axis) := by
  obtain ⟨p, hp⟩ := W.both_inside (some i)
  rw [testO, hp, Op.inflate_subport]
  exact ⟨_, rfl⟩

end O

end Jets.WorkshopV
end OAI.NumberTheory.ShaFiniteness
