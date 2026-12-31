module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Stamping
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank

/-!
# Thin comparison using existing budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open CategoryTheory.Langlands

lemma Tab.rdist_le {X : Type*} [Lattice X] [Ranked X] {o x y : X} {δ}
    (h : Tab o x y δ) : rdist x y ≤ δ := by
  rw [rdist_of_le h.upper]
  have l := h.loss
  rw [gap_eq, gap_eq, sup_eq_left.mpr h.lower, sup_eq_left.mpr (h.lower.trans h.upper)] at l
  linarith

section
open FB BL
universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
  [LengthComplete C] [GenericKit.{u}] {A : Row (FB C)}

lemma Covers.compare {x : system C A} {U : Sb (gen C A.obj)}
    {m δ h W w : ℝ} (c : Covers h x U m (m + δ))
    (hl : m ≤ A.dim⁻¹ * rk U) (δn : 0 ≤ δ)
    (hn : 0 ≤ W) (hw : w ≤ W) (wh : w ≤ h) :
    rdist (packet 0 x w) (cash A (genTail W w U)) ≤ (2*δ)*max w 0 := by
  obtain ⟨-,hx,y,g,k,z,p⟩ := c
  have b : m * max w 0 ≤ gap (cash A (genTail W w U)) 0 := by
    rw [gap_cash, rk_genTail_of_le hw, mul_comm _ (rk _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (le_max_right ..)
  obtain ⟨v,hv,gv⟩ := entry δn (le_max_right ..) (le_max_left ..) wh k z hx p
    (cash_base A hn _) (g.tail hn hw) b
  refine (rdist_triangle _ v _).trans ?_
  rw [rdist_comm v, mul_assoc, two_mul]
  exact add_le_add hv.rdist_le gv.rdist_le

end


open EN ArithmeticIntersections Arith Filter

variable [HaveSys] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [Coherent B.R] [SlopeTensor B.R] [NeutralTensor B.R]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} [(B.prime p).Central]
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
variable (f : Festival B T R) (r : Station I l y) (A : Badges)

variable [BT.AptAPI.{0}] [Complete B.R] [f.lift.Sound]

open _root_.Topology

-- Similar budget to `bridge_of`; keep as a separate supplement to
-- avoid fanout/rebuilds.
theorem thin_of {U} (hr : r.Valid U A) (clear : Clear r A U)
    (conv : ∀ e : EncoreSeat (B.prime p), (FB.system e.C).Convolution)
    (play : Playback f r A U) (hd : f.Ready p) (fb : (f.fleet p).Feedback) :
    Thin f r A U := by
  intro H d hp hl n ε he
  obtain ⟨δ,hδ,h₁,h₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 4*δ ≤ ε :=
    ⟨min 1 (ε/4), by positivity, min_le_left ..,
      (le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mp (min_le_right ..)⟩
  have below : 1 - δ < 1 := by linarith
  have above : 1 < 1 + δ := by linarith
  filter_upwards [eventual_margin _ _ hr, play n 64, loud _ _ _ hr clear fb n,
    (bid_low _ _ hr).eventually (le_mem_nhds below),
    (bid_high _ _ hr hl).eventually (ge_mem_nhds above),
    (hr.lot ⊤).eventually (le_mem_nhds below), hp, hl.ample]
    with i margin play loud lo hi lot hh hh' x hx
  rw [← Station.quota_eq]
  intro e
  let q := r.quota ⊤ A i
  have qm : 0 < q := quota_pos ..
  have hp := pays_rectangle f e r A (conv e) hd d i x hh (W := H) le_rfl hh' (loud _ hx e) <| fun j =>
    ⟨play x hx j _ (hh.trans_le (hh' j.1 j.1.2)).le, margin j⟩
  have low : 0 ≤ (1-δ) * q := mul_nonneg (sub_nonneg.mpr h₁) qm.le
  have upp : (1+δ)*q ≤ (1-δ)*q + (2*δ)*q := by apply le_of_eq; ring
  have cov := (hp.mono low ((le_div_iff₀ qm).mp lo) (((div_le_iff₀ qm).mp hi).trans upp)).2
  constructor
  · obtain ⟨_,_,_,_,k,z,_⟩ := cov
    exact k.trans z
  intro W w hn hw wh
  have lowRank : (1-δ) * q ≤
      (singLab f r A e i).dim⁻¹ * rk (r.cut (vox f e) ⊤ A i x) := by
    rw [singLab_dim, inv_one, one_mul,
      Station.rk_cut _ _ _ _ (hd.member _ e.actual).toValid.rankLaw _ (loud _ hx e)]
    exact (le_div_iff₀ qm).mp lot
  refine (Covers.compare (A := singLab f r A e i) cov lowRank (by positivity) hn hw wh).trans ?_
  rw [show 2 * (2*δ*q) = 4*δ*q by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ qm.le) (le_max_right ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
