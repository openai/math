module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Medium
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPairAttain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.Sb.GradeCyl

/-!
# Packet approximation with kernel quotient spectator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}
variable {S : WireSys B.R.N}

namespace Venue

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {r : ℝ} {t : Tape B.P r} {v : t.Valid} {w : ℝ}
  {e : Venue S} {s : Sample e.base.P G} {l : t.Label G}

namespace Medium

variable (H : e.Medium v s l)
variable [e.R.Coherent]

private def rad (v : t.Valid) (p : Nat.Primes) {u : ℝ} (h₀ : 0 ≤ u) (hw : 0 ≤ w) :
    Mor (tapeWire v h₀) (tapeWire v hw) :=
  t.radT p _ _

include H

private theorem sub_packet (x : (e.F.bundle X).Cut) (hw : 0 ≤ w)
    (f : Profile G) (h₀ : 0 ≤ f.mass) (hf : f.mass ≤ w) {p : Nat.Primes} (hp : p ∈ t.uses) :
    ((e.F.bundle X).gen ◁ₐ e.model.mapGen (rad v p h₀ hw)).pull
        (x.boxPlus ((e.lifted l).source.ker w f)) =
      (tRight _).sub x := by
  rw [Sb.boxPlus_pullR]
  have h := H.label_valid.kernel_rad_pull H.tape_valid hp h₀ hf f
  have hk : (e.model.mapGen (rad v p h₀ hw)).pull
      ((e.lifted l).source.ker w f) = ⊥ :=
    h.trans (H.good.toRankLaws.ker_bot h₀ le_rfl)
  rw [hk,Sb.boxPlus_bot]

theorem attain_packet [S.Attained] (x : (e.F.bundle X).Cut)
    (h : ∀ ε > (0 : ℝ), ∃ (w : ℝ) (hw : 0 ≤ w) (f : Profile G),
      0 < f.mass ∧ f.mass ≤ w ∧
      ∃ p, dist (e.model.pair X (tapeWire v hw) p)
        (x.boxPlus ((e.lifted l).source.ker w f)) < ε * (t.mult * f.mass)) :
    ∃ p, e.cut p = x := by
  apply e.model.attain_pair
  intro ε hε
  obtain ⟨w,hw,f,hf,hle,p,hp⟩ := h ε hε
  have rank : (e.model.bundle (tapeWire v hf.le)).rank = t.mult * f.mass :=
    H.good.source.rank hf.le
  obtain ⟨n,hn⟩ := v.uses_nonempty
  refine ⟨_,S.pre (X ◁ₐ rad v n hf.le hw) p,rank.symm ▸ mul_pos v.mult_pos hf,?_⟩
  rw [e.model.pair_pre_right, ← H.sub_packet x hw f hf.le hle hn, dist_comm, rank]
  exact (Mor.dist_pull_le ..).trans_lt hp

end Medium
end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
