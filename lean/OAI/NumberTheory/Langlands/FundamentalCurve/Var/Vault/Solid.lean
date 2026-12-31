module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Join
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Motion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Regulated
import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Extend
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
Arithmetic regulation
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}

namespace Vault

variable (Q : Vault D L)
variable {m n d : Machine L.P} {A B : Shape}
variable {E : Clear U R}
variable [OnClock D] [NozzleAPI] [U.CI]

lemma model (hn : L.Green n) (p : Q.H.Pulse A) (f : A.pos ↪ n.A.pos) (E) :
    Nonempty (Q.voice.Model n p f E) := by
  obtain ⟨b,h⟩ := Q.broadcast_soft p f hn E
  exact ⟨{
    L := Sb (Dye (Q.hold n E))
    see := (amber U R).toAF.sub ∘ (Q.board n E).pull
    top := by
      rw [Function.comp_apply, ← Q.board_range, ← Mor.push_top,
        (Q.board_monic n E).pull_push, AF.sub_top]
    bot := by rw [Function.comp_apply, ← Mor.push_bot (Q.board n E), (Q.board_monic n E).pull_push, AF.sub_bot]
    inf u v := by simp only [Function.comp_apply, Mor.pull_inf, (amber_exact U R).sub_inf]
    rank := by
      intro u hu
      have sc : (amber U R).toAF.Scales 1 :=
        AF.scales_one_iff.mpr ⟨amber_exact .., amber_len _ _⟩
      refine (show _ = rk ((Q.board n E).pull u) from sc.sb_eq _).trans ?_
      exact ((len _).sb_push_monic (Q.board_monic n E) _).symm.trans
        (congrArg rk (Q.put_back hu))
    φ := b.degree
    nonpos := h.hard.nonpos
    zero := h.hard.degree_top
    cost t J := by
      simp only [voice]
      rw [div_mul_cancel₀ _ (L.jewel.positive hn).ne', buy, h.cash_eq, CutTilt.refMap_comp]
      rfl
  }⟩

omit [OnClock D] [NozzleAPI] [U.CI] in
lemma pull_wing {u : Sb (n.amb ⊗ₒ E)} (hu : L.Scope n u) (F : Clear U R) :
    (Q.board n _).pull (wing u (⊤ : Sb F)) = wing ((Q.board n E).pull u) ⊤ := by
  have p : (Q.board n (E ⊗ₒ F)).push (wing ((Q.board n E).pull u) ⊤) = wing u ⊤ := by
    unfold wing
    rw [← Mor.seq_push, show (tAssoc ..).hom ≫ₐ (Q.board n (E ⊗ₒ F)) =
        ((Q.board n E) ▷ₐ F) ≫ₐ (tAssoc ..).hom by unfold board; strings,
      Mor.seq_push, Sb.push_tensor, Q.put_back hu, Mor.aid_push]
  rw [← p, (Q.board_monic n _).pull_push]

variable [ChargeTensorAPI] [PriceTheorem] [SurfaceTheorem]

lemma regulated : Q.voice.Regulated where
  toAudible := Q.audible
  model := Q.model
  amp := by
    intro n A hn p f E F t J hJ
    have h : Fold ((Q.broadcast n E p f).tensor (.idle D F)) (Q.broadcast n (E ⊗ₒ F) p f)
        (tAssoc ..) := by unfold broadcast; rw [← idle_tensor]; exact .assoc ..
    have g := h.symm.soft (Q.broadcast_soft p f hn _)
    have e := h.buy_eq g t ((J.refMap (Q.board n E).pull).refMap (fun x => x.tensor ⊤))
    rw [buy_tensor (Q.broadcast_soft p f hn _) (hard_idle ..).soft g.small] at e
    simp only [voice]
    rw [div_mul_eq_mul_div, mul_comm _ ((len _) F), ← e]
    congr 2
    simp only [← CutTilt.refMap_comp]
    exact List.map_congr_left fun j hj => congrArg _ (Q.pull_wing (hJ j hj) F)
  scale := by
    intro s hs
    let w : TimeGroup G := (Multiplicative.ofAdd (Real.log s),1)
    have hw : w.scale = s := Real.exp_log (NNReal.coe_pos.mpr hs)
    refine ⟨Q.π w, Q.unitary w, ?_⟩
    intro m E X hx z t J hJ
    obtain ⟨p,_,hp⟩ := Q.audible.key
    obtain ⟨W,l,n,i,hi⟩ := Voice.Audible.quote_exists hx z
    obtain ⟨q,h⟩ := Q.spin p (tendsto_const_nhds (x := w))
    have u := Q.audible.rules.consistent (J.rescale s) q (s*t) i
      (by rw [CutTilt.uses_rescale]; exact hJ) l hi
    have k : Q.voice.col q = Q.turn w := by
      exact (show Q.voice.col q = Q.voice.col p * Q.turn w from h.col).trans
        (by rw [hp, M.eye_mul])
    rw [k, turn, hw, Matrix.mul_smul] at u
    erw [u, Q.audible.key_price hp J hJ l hi]
    unfold Voice.tune Voice.report
    rw [CutTilt.refMap_rescale, show s = ratio w from NNReal.eq hw.symm]
    exact h.bid hi.green _ _ _

end Vault
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
