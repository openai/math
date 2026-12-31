module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Lengths
import OAI.NumberTheory.Langlands.Panel.PanelNormalize
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Excluding a spike

Main arithmetic consequence of the geometry.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP

open Analysis.Langlands ArithmeticGeometry.Langlands

open _root_.Filter Real Corner
open Incidence.Packets

variable {I : Type} {U : UFrame I} {T : I → ℝ}

open Incidence.Packets.Height
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K)

variable {w : FinPlace ℚ → ℝ} {bad : Set (FinPlace ℚ)} {α N : ℝ}
variable {R : Rows (AbsGal ℚ) K} (tower : Tower R bad)

private theorem allowed (ht : Huge (U.cls T)) {W : I → ℝ}
    (hw : ∀ᶠ i in U.f, T i ≤ W i) (hn : ∀ᶠ i in U.f, W i ≤ T i ^ N)
    (k : ℕ) :
    ∀ᶠ i in U.f, let d := depth c (W i)
      tower.field k ≤ tower.field d ∧
        Allowed bad (N+1) (T i) (tower.field d) := by
  have cmp := depth_cmp c ht hw
  have rd : ∀ᶠ i in U.f, tower.factor * (depth c (W i)+1:ℝ) ≤ T i ^ (N+1) := by
    growth [ht, hw, hn, cmp]
  have kd : ∀ᶠ i in U.f, k ≤ depth c (W i) := by growth [ht, cmp]
  filter_upwards [rd, kd] with i hr hk
  exact ⟨tower.mono hk, tower.unram _, (tower.rd _).trans hr⟩

include tower

variable {c}

public theorem no_sample [Panel.BookAPI] [Panel.EvalAPI]
    (pad : SparsePadding.{0}) (cross : ∃ J, 0 ≤ J ∧ Tile.Cross.{0} J)
    (frames : ∀ k, ∃ f, FramesRule c R k f) (pkt : PacketTheorem)
    (finite : bad.Finite) (houseW : House c R bad w) :
    NoSample w := by
  intro α α0 α1 N
  obtain ⟨J, hJ, cross⟩ := cross
  obtain ⟨k, frame⟩ := R.col_frame_basis
  obtain ⟨f, fr⟩ := frames k
  obtain ⟨B, hB, has⟩ := pkt (tower.field (k+1)) bad (N+1) α finite α0 α1
  have B0 : 0 < B := zero_lt_one.trans_le hB
  refine at_top_via_huge ?_
  intro U T top spikes
  simp only [not_not, Spike, U.eventually_exists, eventually_and] at spikes
  obtain ⟨W, u, v, hw, hn, large, small, sample⟩ := spikes
  have ht := huge top
  have big := (depth_cmp c ht hw).2
  have A0 := amplitude_pos R
  have low := reject ht large R A0 B0
  have cost : ∀ᶠ i in U.f, B*mass (v i) ≤ toll (T i) := by
    growth unfold [toll] [ht, small, B0]
  suffices ff : ∀ᶠ _i in U.f, False from ff.exists.choose_spec
  filter_upwards [allowed c tower ht hw hn (k+1), sample, cost, low,
    top.eventually has, rate_pos K ht big, enough_range c ht hw,
    enough_shelf c ht R big fr hJ cross, good_mesh ht] with
    i ok sample cost low packet rp range shelf mesh
  let n := depth c (W i)
  obtain ⟨P, Q⟩ := packet _ ok.1 ok.2 (Tape R n × Book.Pad (Tape R n)) _ rp
  obtain ⟨Q⟩ := Q
  obtain ⟨a, b, d, range⟩ := range
  have s := shelf b (range.bd.trans range.dn) P.X P.len_X _ P.left.rate_eq
    (Panel.sparse_left pad P.panel)
  exact low.2.not_ge (checkpoint ⟨P.len_X, mesh.1, mesh.2.1, mesh.2.2⟩ Q houseW
    (tower.covers n) (tower.covers _) frame s (by rw [P.left.rate_eq]; exact range)
    sample cost low.1)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
