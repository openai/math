module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowFlat
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.RankPP.RankLip
import Mathlib.Tactic.Linarith

/-!
# Uniqueness from flat density

If flat presentations are dense for one reading, then any other reading
agreeing with it on trials in generator inputs agrees on **all** trials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open scoped Ac
open Filter

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {p q : WinRead S} {d : ℝ} {X : C}

/-- Generator inputs (from either subsystem). -/
abbrev Gens (H K : S.Sub) (X : C) := {x : S.pred X // H.mem x ∨ K.mem x}

/-- Agreement on all trials with generator inputs. -/
def GenSame (p q : WinRead S) (H K : S.Sub) : Prop :=
  ∀ {X} (t : PPTrial (Gens H K) ℝ X),
    p.val t Subtype.val id = q.val t Subtype.val id

variable {H K : S.Sub}

private def joint (m : Merge H K X) : PPTrial (Gens H K) ℝ m.Y :=
  .sup (.cut ⟨m.left, Or.inl m.left_mem⟩) (.cut ⟨m.right, Or.inr m.right_mem⟩)

private def merged (m : Merge H K X) : PPTrial (Gens H K) ℝ X :=
  .pre m.f (joint m)

theorem GenSame.flat (h : GenSame p q H K) (hp : p.Good d) (hq : q.Good d)
    {m : Merge H K X} (hm : m.Flat p.sp) : m.Flat q.sp := by
  have rk (Y) (x : S.pred Y) (t : PPTrial (Gens H K) ℝ Y)
      (e : p.sp x = p.trial t Subtype.val id) :
      rk (q.sp x) = rk (q.trial t Subtype.val id) := by
    rw [hq.rk_sp, ← hp.rk_sp, e]
    exact h t
  have e : q.sp (m.left ⊔ m.right) = q.sp m.left ⊔ q.sp m.right :=
    (eq_of_le_of_rk_ge (hq.obs.le_sp_sup ..) (rk _ _ (joint m) hm.joint).le).symm
  refine ⟨e, eq_of_le_of_rk_ge ?_ (rk _ _ (merged m) hm.final).ge⟩
  rw [← e]
  exact hq.obs.sp_pre_le ..

theorem GenSame.val (h : GenSame p q H K)
    {V : C → Type*} {I : Type*} (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ)
    (hx : ∀ ⦃Y⦄ (i : V Y), H.mem (x i) ∨ K.mem (x i)) :
    p.val t x a = q.val t x a := by
  simpa only [val_rename, id_eq] using h (t.rename (Sum.map (fun i => ⟨x i,hx i⟩) a))

variable {P : ∀ {X}, Merge H K X → Prop}

private def Approximates (P : ∀ {Z}, Merge H K Z → Prop) (Q : C) (ε : ℝ)
    (t : PPTrial S.pred ℝ X) (u : PPTrial (Gens H K) ℝ (X ⊗ₒ Q)) : Prop :=
  ∀ (p : WinRead S) (d : ℝ), p.Good d →
    (∀ ⦃Z⦄ (m : Merge H K Z), P m → m.Flat p.sp) →
      dist (p.ten.cyl Q (p.trial t id id)) (p.trial u Subtype.val id) ≤
        max d 0 * (ε * S.mass Q)

private theorem dist_lattice (x y x' y' : p.pred X) (d ε w : ℝ)
    (h : dist x x' ≤ d * (ε/2 * w)) (g : dist y y' ≤ d * (ε/2 * w)) :
    dist (x ⊔ y) (x' ⊔ y') ≤ d * (ε * w) ∧
    dist (x ⊓ y) (x' ⊓ y') ≤ d * (ε * w) := by
  have hsum : dist (x ⊔ y) (x' ⊔ y') + dist (x ⊓ y) (x' ⊓ y') ≤ d * (ε * w) :=
    calc
      _ ≤ dist x x' + dist y y' := rdist_sup_add_rdist_inf ..
      _ ≤ _ := by linarith only [h,g]
  exact ⟨(le_add_of_nonneg_right dist_nonneg).trans hsum,
    (le_add_of_nonneg_left dist_nonneg).trans hsum⟩

private theorem approx_filter (l : Filter C)
    (hf : ∀ ⦃Y⦄ (y : S.pred Y) (ε : ℝ), 0 < ε → ∀ᶠ Q in l,
      ∃ m : Merge H K (Y ⊗ₒ Q), P m ∧ dist (S.ten.cyl Q y) m.out ≤ ε * S.mass Q)
    (t : PPTrial S.pred ℝ X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Q in l, ∃ u, Approximates P Q ε t u := by
  induction t generalizing ε with
  | var i =>
    cases i with
    | inl x =>
      filter_upwards [hf x ε hε] with Q hQ
      obtain ⟨m, hm, he⟩ := hQ
      refine ⟨merged m, fun p d h k => ?_⟩
      change dist (p.ten.cyl Q (p.sp x))
        (p.pre m.f (p.sp m.left ⊔ p.sp m.right)) ≤ _
      rw [← (k m hm).final, ← h.sp_cyl]
      exact (h.dist_sp ..).trans (mul_le_mul_of_nonneg_left he (le_max_right ..))
    | inr i =>
      refine Eventually.of_forall fun Q => ⟨.mark i, fun p d h _ => ?_⟩
      change dist (p.ten.cyl Q (p.mark i _)) (p.mark i _) ≤ _
      rw [h.cyl_mark, dist_self]
      exact mul_nonneg (le_max_right ..) (mul_nonneg hε.le (S.mass_nonneg _))
  | top =>
    refine Eventually.of_forall fun Q => ⟨.top, fun p d h _ => ?_⟩
    rw [trial_top, trial_top, TensorPP.cyl_top, dist_self]
    exact mul_nonneg (le_max_right ..) (mul_nonneg hε.le (S.mass_nonneg _))
  | bot =>
    refine Eventually.of_forall fun Q => ⟨.bot, fun p d h _ => ?_⟩
    rw [trial_bot, trial_bot, TensorPP.cyl_bot, dist_self]
    exact mul_nonneg (le_max_right ..) (mul_nonneg hε.le (S.mass_nonneg _))
  | sup _ _ ha hb =>
    filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε)] with Q h₁ h₂
    obtain ⟨u, hu⟩ := h₁
    obtain ⟨v, hv⟩ := h₂
    refine ⟨u.sup v, fun p d h k => ?_⟩
    rw [trial_sup, p.ten.cyl_sup]
    exact (dist_lattice _ _ _ _ _ _ _ (hu p d h k) (hv p d h k)).1
  | inf _ _ ha hb =>
    filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε)] with Q h₁ h₂
    obtain ⟨u, hu⟩ := h₁
    obtain ⟨v, hv⟩ := h₂
    refine ⟨u.inf v, fun p d h k => ?_⟩
    rw [trial_inf, p.ten.cyl_inf]
    exact (dist_lattice _ _ _ _ _ _ _ (hu p d h k) (hv p d h k)).2
  | map f _ ha =>
    filter_upwards [ha ε hε] with Q hQ
    obtain ⟨u, hu⟩ := hQ
    refine ⟨u.map (f ▷ₐ Q), fun p d h k => ?_⟩
    rw [trial_map, p.ten.cyl_map]
    exact (p.dist_map ..).trans (hu p d h k)
  | pre f _ ha =>
    filter_upwards [ha ε hε] with Q hQ
    obtain ⟨u, hu⟩ := hQ
    refine ⟨u.pre (f ▷ₐ Q), fun p d h k => ?_⟩
    rw [trial_pre, p.ten.cyl_pre]
    exact (p.dist_pre ..).trans (hu p d h k)

/-- Uniform approximation of any reading trial by a generator trial (up to
spectator), for all readings respecting flat presentations. -/
theorem approx_trial (hf : FlatDense H K P) (t : PPTrial S.pred ℝ X)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : C, 0 < S.mass Q ∧
      ∃ u : PPTrial (Gens H K) ℝ (X ⊗ₒ Q),
        ∀ (p : WinRead S) (d : ℝ), p.Good d →
          (∀ ⦃Z⦄ (m : Merge H K Z), P m → m.Flat p.sp) →
          dist (p.ten.cyl Q (p.trial t id id)) (p.trial u Subtype.val id) ≤
            max d 0 * (ε * S.mass Q) := by
  obtain ⟨l, hl, hq, ha⟩ := hf
  exact (hq.and (approx_filter l ha t ε hε)).exists

private theorem equal (x y c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ w : ℝ, 0 < w ∧ ∃ z,
        |x*w-z| ≤ max c 0 * (ε*w) ∧
        |y*w-z| ≤ max c 0 * (ε*w)) :
    x = y := by
  by_contra ne
  have hpos : 0 < 2 * max c 0 + 1 := by linarith only [le_max_right c 0]
  let ε := |x-y| / (2 * max c 0 + 1)
  have he : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) hpos
  have hx : ε * (2 * max c 0 + 1) = |x-y| := div_mul_cancel₀ _ hpos.ne'
  obtain ⟨w, hw, z, hxz, hyz⟩ := h ε he
  have h' := abs_sub_le (x*w) z (y*w)
  rw [abs_sub_comm z, ← sub_mul, abs_mul, abs_of_pos hw, ← hx] at h'
  linarith only [hxz, hyz, h', mul_pos he hw]

theorem GenSame.same (h : GenSame p q H K)
    (hp : p.Good d) (hq : q.Good d)
    (hf : FlatDense H K (fun m => m.Flat p.sp)) :
    p.Same q := by
  refine Same.of_core fun Y t => equal _ _ d fun ε hε => ?_
  obtain ⟨Q, hw, u, hu⟩ := approx_trial hf t ε hε
  refine ⟨S.mass Q, hw, p.val u Subtype.val id, ?_, ?_⟩
  · rw [WinRead.val, ← hp.rk_cyl]
    exact (abs_rk_sub_le_rdist ..).trans (hu p d hp (fun _ _ => id))
  · rw [h, WinRead.val, ← hq.rk_cyl]
    exact (abs_rk_sub_le_rdist ..).trans (hu q d hq (fun _ _ => h.flat hp hq))

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
