module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Console.ConsoleRow
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Volume
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AbelBipro

/-! # Panel honesty -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {X B : D} {K J : Type}

namespace Console
variable [Fintype J] {M : J → Layout B} (c : Console X M)


variable {U : D}

omit [Abel D] [Measured D] in
/-- Fill all ports independently. -/
lemma fill (x y : Mor U (X ⊗ₒ B))
    (z : ∀ j, Beats B (c.item j).c.Z U) :
    ∃ u : Mor U (c.host ⊗ₒ B), u ≫ₐ c.p ▷ₐ B = x ∧ u ≫ₐ c.q ▷ₐ B = y ∧
      ∀ j i, u ≫ₐ c.w j i ▷ₐ B = z j i := by
  let f : (i : c.ports) → Mor U (c.wire i ⊗ₒ B)
    | .inl b => chord x y b
    | .inr e => z e.1 e.2
  let u := bipro.lift f ≫ₐ ((tRight B).biproIso c.wire).inv
  have e i : u ≫ₐ (tRight B).map (bipro.proj c.wire i) = f i := by
    rw [show u = bipro.lift f ≫ₐ _ by rfl,Mor.seq_assoc,
      AF.biproIso_inv_proj]
    exact bipro.lift_proj ..
  exact ⟨u,e (.inl false),e (.inl true),fun j i => e (.inr ⟨j,i⟩)⟩


variable {p ε δ : ℝ} {f : J → Quiz (X ⊗ₒ B)}
variable {P : Sb (bip (X ⊗ₒ B) (X ⊗ₒ B))}
variable (fit : ∀ j, (c.item j).Fits (f j) p ε)
variable (score : RightOn P f ε δ)
include fit score

private lemma sound (v : Mor U (c.host ⊗ₒ B)) (h : v ≫ₐ c.panel = 0) :
    (len D).rk (v ≫ₐ c.pair ≫ₐ P.proj) ≤ δ := by
  rw [←Mor.seq_assoc,pair,bip.seq_lift]
  refine score.false_case _ _ fun j => ?_
  have s := (fit j).sound U (v ≫ₐ c.p ▷ₐ B) (v ≫ₐ c.q ▷ₐ B)
    (fun i => v ≫ₐ c.w j i ▷ₐ B)
  rw [← (c.item j).reads] at s
  change _ ≤ (len D).rk (v ≫ₐ c.eye j) + ε at s
  rw [←c.panel_proj,← Mor.seq_assoc,h,Mor.zero_seq,(len D).rk_zero,zero_add] at s
  exact s

private lemma lift (a : Mor U (bip (X ⊗ₒ B) (X ⊗ₒ B))) (ha : a.range ≤ P) :
    ∃ v : Mor U (c.host ⊗ₒ B), v ≫ₐ c.pair = a ∧
      (len D).rk (v ≫ₐ c.panel) ≤ Fintype.card J * (δ+ε) := by
  let x := a ≫ₐ bip.fst
  let y := a ≫ₐ bip.snd
  have e : bip.lift x y = a := bip.lift_eta a
  have sc := score.true_case x y (by rwa [e])
  choose z hz using fun j => (fit j).complete U x y
  obtain ⟨v,hx,hy,hz'⟩ := c.fill x y z
  refine ⟨v,by rw [pair,bip.seq_lift,hx,hy,e], ?_⟩
  rw [panel, Mor.seq_sum,← nsmul_eq_mul,← Finset.card_univ,←Finset.sum_const]
  refine (Volume.rk_sum ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [leg,←Mor.seq_assoc]
  refine ((len D).rk_seq_le_left ..).trans ?_
  rw [eye,Button.reads,hx,hy,show (fun i => v ≫ₐ c.w j i ▷ₐ B) = z j from funext (hz' j)]
  exact (hz j).trans (add_le_add (sc j) le_rfl)

lemma distance :
    (len D).sbDist P (c.pair.push c.panel.ker) ≤ Fintype.card J * (δ+ε) + δ := by
  let Q := c.pair.push c.panel.ker
  obtain ⟨v,e,h⟩ := c.lift fit score P.incl (by rw [Sb.range_incl])
  rw [←Sb.dist_eq]
  change gap P Q + gap Q P ≤ _
  rw [Sb.gap_eq_rk,Mor.gap_push_eq_rk]
  refine add_le_add (((len D).rk_le_of_ker_le ?_).trans h)
    (c.sound fit score _ (by rw [←Mor.range_le_ker_iff,Sb.range_incl]))
  rw [←e,Mor.seq_assoc,Mor.ker_seq,Mor.ker_seq,Mor.ker_seq,Sb.ker_proj]
  exact v.pull_mono (c.pair.push_le_iff.mp le_rfl)

end Console
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
