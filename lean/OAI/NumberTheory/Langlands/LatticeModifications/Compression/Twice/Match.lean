module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Job
public import OAI.NumberTheory.Langlands.FinLaw.EntropyPi
import OAI.NumberTheory.Langlands.FinLaw.Integer

/-!
# Matching fine and coarse messages

Deconvolution provides a fine letter for coarse message + refined
noise, with small remainder (relative to the fine blur) after a correction
of small entropy. The gate depends only on message data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open FinLaw Real Budget

private lemma code {α : Type} (p : FinLaw α) (X Y : α → ℤ)
    (hy : ∀ a, Y a =0 → X a = 0)
    {q : ℝ} (rare : p.expect (fun a => |(Y a : ℝ)|) ≤ q)
    {h : ℝ} (hp : 0 < h) (hu : h ≤ 1)
    (moment : h ^ 2 * p.expect (fun a => |(X a : ℝ)|) ≤ q) :
    p.entropy X ≤
      (2 * (1 + 2 * log h⁻¹) * q + 2 * q) + 9 * q ^ (2 / 3 : ℝ) := by
  refine (p.refines_left X Y).entropy_le.trans ?_
  rw [entropy_pair]
  refine add_le_add ?_ (p.entropy_int_le_pow _ rare)
  have hl : 0 ≤ log h⁻¹ := log_nonneg (by rwa [one_le_inv₀ hp])
  calc
    _ ≤ (p.map Y).expect (fun y =>
          2 * (1 + 2 * log h⁻¹)* |(y : ℝ)| +
          2 * (h ^ 2 * (p.given Y y).expect (fun a => |(X a : ℝ)|))) := by
      rw [condEntropy_eq]
      refine expect_mono _ ?_
      intro y hm
      let m := (p.given Y y).expect (fun a => |(X a : ℝ)|)
      have mn : 0 ≤ m := expect_nonneg _ (fun _ _ => abs_nonneg _)

      change (p.given Y y).entropy X ≤ _ + 2 * (h ^ 2 * m)
      by_cases he : y = 0
      · rw [(entropy_eq_zero_iff ..).mpr
          ⟨0, fun a ha => hy a (((p.mem_support_given hm _).mp ha).2.trans he)⟩]
        positivity
      refine ((p.given Y y).entropy_int_le_log X (le_refl m)).trans ?_
      apply le_trans _ (add_le_add_left (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ |(y : ℝ)| by norm_cast; rw [abs_eq_max_neg]; omega)) _)
      have a := log_le_sub_one_of_pos (show 0 < h ^ 2 * (1 + m) by positivity)
      rw [log_mul (by positivity) (by positivity), log_pow] at a
      rw [log_inv]
      have b := pow_le_one₀ hp.le hu (n := 2)
      norm_num at a
      linear_combination 2 * a + 2 * b
    _ ≤ _ := by
      rw [expect_add, expect_const_mul, expect_const_mul, expect_const_mul,
        p.expect_given Y (fun _ a => |(X a : ℝ)|), expect_map]
      gcongr

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

open scoped BigOperators
private lemma avg {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (unif α).expect f = 𝔼 a, f a := by
  rw [expect_unif, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Nat.card_eq_fintype_card]

def rareCost (d : Budget) :=
  d.L * ((2 * (1 + 2 * d.L) * (d.L * d.ε) + 2 * (d.L * d.ε)) + 9 * (d.L * d.ε) ^ (2 / 3 : ℝ))

lemma tiny_rareCost : Tiny rareCost :=
  let h := tiny_ε.mul_left tame_L
  let t := (Tame.const 2).mul ((Tame.const 1).add ((Tame.const 2).mul tame_L))
  (((h.mul_left t).add (h.const_mul 2)).add ((h.rpow (2 / 3)).const_mul 9)).mul_left tame_L

variable (s : Job ι B d F C)

structure Match where
  e : Gate ι F C s.aux s.rest s.P
  z (a : s.Guest) : (e.symm a).2 = (s.refine.symm a.2.1).1
  correction : s.Guest → V ι
  tick a i : correction a i ∈ ticks s.τ
  err : (unif s.Guest).expect (fun a =>
      ‖(s.f.m (e.symm a).1).1 -
        ((s.c.m a.1).1 + s.restSlice.strip.atV a.2.1 + correction a)‖) ≤ d.L * s.g
  rare : (unif s.Guest).entropy correction ≤ rareCost d

namespace Job

private abbrev WJ (s : Job ι B d F C) := (C.prod s.P).prod s.J

private def jumpV (j : ι→ℤ) : V ι := fun i => s.τ * (j i : ℝ)

private def errV (v : F) (w : C) (l : s.Rst.noise.lab) (j : ι→ℤ) :=
  (s.f.m v).1 - ((s.c.m w).1 + s.restSlice.strip.atV l + s.jumpV j)

private lemma ratios :
    s.τ / s.R ≤ s.b / s.R ∧ s.b / s.R ≤ d.ε :=

  ⟨div_le_div_of_nonneg_right s.auxSlice.strip.limit s.R_pos.le,
    (div_le_iff₀ s.R_pos).mpr s.setup.side_le⟩

open Classical in
private lemma one (sm : d.L * d.ε ≤ 1) (z : s.Z.noise.lab) :
    ∃ (e : F ≃ s.WJ) (j : F → ι → ℤ),
      (unif F).expect (fun v => ‖s.errV v (e v).1.1 (s.refine (z, (e v).2)) (j v)‖) ≤ d.L * s.g ∧
      (unif F).expect (fun v => if j v = 0 then 0 else 1) ≤ d.L * d.ε ∧
      s.τ / s.R * (unif F).expect (fun v => ‖j v‖) ≤ d.L := by
  let : Fintype F := Fintype.ofFinite _
  have r := s.R_pos
  have g := s.g_pos
  have t := s.τ_pos
  have room : s.W.C * (s.b / s.R) ≤ d.L * d.ε :=
    mul_le_mul s.setup.width s.ratios.2 (div_nonneg s.b_pos.le r.le) d.pos.le
  have hg : s.g / s.R ≤ s.τ / s.R * (s.b / s.R) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right s.setup.ratio r.le
  have hn : s.τ / s.R = s.g / s.R * s.n := by rw [s.setup.scale]; ring
  have hz : ‖s.R⁻¹ • s.auxSlice.strip.atV z‖ ≤ s.b / s.R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr r), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (s.auxSlice.strip.bound z) r.le

  obtain ⟨e, j, err, rare, moment⟩ := s.W.twice s.setup.fine_width
    (s.W.pad s.setup.coarse_width s.P)
    (div_pos t r) s.ratios.1 (s.ratios.2.trans d.upper) (by
      rw [zero_add]
      exact (mul_le_mul_of_nonneg_left s.ratios.1 s.W.C_pos.le).trans (room.trans sm))
    (div_pos g r) hg hn (by rw [s.setup.size]; simp [Nat.card_prod]) _ hz
  refine ⟨e, j, ?_, by rw [avg]; exact rare.trans room,
    by rw [avg]; exact moment.trans s.setup.width⟩
  apply le_of_mul_le_mul_left _ (inv_pos.mpr r)
  rw [← expect_const_mul, avg]
  convert err.trans (((mul_le_mul_of_nonneg_right s.setup.width (div_pos g r).le)).trans
    (le_of_eq (show _ = s.R⁻¹ * (d.L * s.g) by ring))) using 1
  congr 1
  funext v
  rw [← show ‖s.R⁻¹‖=s.R⁻¹ from Real.norm_of_nonneg (inv_pos.mpr r).le, ← norm_smul]

  rw [Real.norm_of_nonneg (inv_pos.mpr r).le]
  congr 1
  erw [errV, s.residue.join_at s.auxSlice.strip s.restSlice.strip z (e v).2]
  ext i
  simp only [jumpV, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Strip.atV]
  ring!

private def forward (e: s.Z.noise.lab → F ≃ s.WJ) :
    Lab.Gate (s.Z.noise.lab.prod F) s.Guest where
  toEquiv := {
    toFun x := ((e x.1 x.2).1.1, s.refine (x.1, (e x.1 x.2).2), (e x.1 x.2).1.2)
    invFun x := let a := s.refine.symm x.2.1; (a.1, (e a.1).symm ((x.1, x.2.2), a.2))
    left_inv x := by simp
    right_inv x := by simp
  }
  isMap' := trivial

open Classical in
private lemma rare (j : s.Guest → ι → ℤ)
    (rare : (unif s.Guest).expect (fun a => if j a = 0 then 0 else 1) ≤ d.L * d.ε)
    (moment : s.τ / s.R * (unif s.Guest).expect (fun a => ‖j a‖) ≤ d.L) :
    (unif s.Guest).entropy (fun a => s.jumpV (j a)) ≤ rareCost d := by
  let p := unif s.Guest
  let Y a : ℤ := if j a = 0 then 0 else 1
  have t := div_pos s.τ_pos s.R_pos

  have he := s.ratios.1.trans s.ratios.2
  have hl : log (s.τ / s.R)⁻¹ ≤ d.L := by rw [inv_div]; exact s.setup.log_mesh
  refine (p.refines_comp j s.jumpV).entropy_le.trans ((p.entropy_joint_le
    (fun i a => j a i)).trans ?_)
  have de := d.positive
  have dl := d.pos
  unfold rareCost
  apply le_trans _ (mul_le_mul_of_nonneg_right s.setup.dim (by positivity))
  rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => (code p _ Y ?_ ?_ t (he.trans d.upper) ?_).trans
    (show _ ≤ _ + 9 * (d.L * d.ε) ^ (2 / 3 : ℝ) from add_le_add (by gcongr) le_rfl)
  · intro a ha
    simp [Y] at ha
    simp [ha]
  · refine (p.expect_mono ?_).trans rare
    intros; dsimp [Y]; split <;> simp
  · rw [pow_two, mul_assoc, mul_comm d.L]
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (p.expect_mono ?_) t.le).trans moment) t.le).trans
        (mul_le_mul_of_nonneg_right he dl.le)
    intro a _
    exact norm_le_pi_norm (j a) i

lemma matching (sm : d.L * d.ε ≤ 1) : Nonempty (Match s) := by
  classical
  choose e j err rare moment using s.one sm
  let f := s.forward e
  let back (a : s.Guest) := j (f.symm a).1 (f.symm a).2
  have wash (z v) : back (f (z, v)) = j z v := by simp [back]
  have E (g : s.Guest → ℝ) : (unif s.Guest).expect g =
      (unif s.Z.noise.lab).expect fun z => (unif F).expect fun v => g (f (z, v)) := by
    rw [← map_unif_equiv f.toEquiv, expect_map]
    erw [unif_prod, expect_prod]
    rfl
  refine ⟨{
    e := (Lab.Gate.swap ..).trans f
    z := fun _ => rfl
    correction := fun a => s.jumpV (back a)
    tick := ?_
    err := ?_
    rare := s.rare back ?_ ?_
  }⟩
  · intro a i
    exact ⟨back a i, (zsmul_eq_mul ..).trans (mul_comm ..)⟩
  · change (unif s.Guest).expect (fun a => ‖s.errV (f.symm a).2 a.1 a.2.1 (back a)‖) ≤ _
    rw [E]
    simp_rw [Lab.Gate.symm_apply_apply, wash]
    exact expect_le _ (fun z _ => err z)
  · rw [E]
    simp_rw [wash]
    exact expect_le _ (fun z _ => rare z)
  · rw [E, ← expect_const_mul]
    simp_rw [wash]
    exact expect_le _ (fun z _ => moment z)

end Job
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
