module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Buffered
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart
public import OAI.NumberTheory.Langlands.Degree.CompatDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Buffer.Overlay
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Climbs.Exchange
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeCol
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# Mixed compatibility

Buffered approximation by column cuts that themselves earn the
mixed payment implies compatibility. For PD Stage tests; in
unnormalized total units (before central shifts).
The PD assumptions supply an actual degree model on each column
for applying the Overlay criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Spindle Entangle
namespace Sheet

open CategoryTheory.Langlands

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {X Y : C}

variable [Measured C]

variable [LengthComplete C] [Abel N] [Measured N]

theorem has_room_model [TensorExact C]
    (L : S.Laws) {s : Sheet S X} (hs : s.Valid)
    {Ξ : M.Sq s.w.pos} (h : M.PD Ξ) :
    ∃ D : Degree (Sb X), Models s.reg (fun U => M.eval (s.g U) Ξ) D := by
  obtain ⟨G, hG⟩ := L.model (E := s.E) h
  let D : Degree (Sb X) := {
    toFun := fun U => G (s.inc.push U)
    bot := by rw [Mor.push_bot, G.bot]
    top_ne_bot := by
      rw [hG, Stage.extended, ite_eq_left (show S.Regular _ _ _ from hs.reg_top L)]
      exact EReal.coe_ne_bot _
    bounded := G.bounded.imp fun _ g _ => g _
    supermod := by
      intro u v
      dsimp only
      rw [Mor.push_sup, hs.monic.push_inf]
      exact G.supermod ..
    usc := G.usc.comp s.inc.continuous_push
  }
  refine ⟨D, ?_, ?_⟩
  · intro u hu
    unfold reg at hu
    change G (s.inc.push u) = _
    rw [hG, Stage.extended, ite_eq_left hu]
    rfl
  · intro u hu
    unfold reg at hu
    change G (s.inc.push u) = _
    rw [hG, Stage.extended, ite_eq_right hu]

private theorem climbs_room (L : S.Laws) {w : Ctx Noise} {Ξ : M.Sq w.pos} (h : M.PSD Ξ)
    {A B : N} {a : Mor X (S.room w A)} {b : Mor Y (S.room w B)}
    {D : Degree (Sb X)} {G : Degree (Sb Y)}
    (md : Models (fun u => S.Regular _ _ (a.push u)) (fun u => S.d Ξ (a.push u)) D)
    (mg : Models (fun v => S.Regular _ _ (b.push v)) (fun v => S.d Ξ (b.push v)) G)
    (hb : b.Monic) (g : Mor A B)
    {f : Mor X Y} (sq : f ≫ₐ b = a ≫ₐ S.move w g) :
    Climbs f D G := by
  intro u v
  by_cases hu : S.Regular _ _ (a.push u)
  swap
  · simp [md.off hu]
  by_cases hv : S.Regular _ _ (b.push v)
  swap
  · simp [mg.off hv]
  have e : a.push (u ⊓ f.pull v) = a.push u ⊓ (S.move w g).pull (b.push v) := by
    rw [← Mor.push_inf_pull, ← Mor.seq_pull, ← sq, Mor.seq_pull, hb.pull_push]
  have e' : b.push (f.push u ⊔ v) = (S.move w g).push (a.push u) ⊔ b.push v := by
    rw [Mor.push_sup, ← Mor.seq_push, sq, Mor.seq_push]
  have reg : S.Regular _ _ (a.push (u ⊓ f.pull v)) :=
    e.symm ▸ L.regular_inf hu (L.regular_pull g hv)
  have reg' : S.Regular _ _ (b.push (f.push u ⊔ v)) :=
    e'.symm ▸ L.regular_sup (L.regular_push g hu) hv

  rw [md.on hu, mg.on hv, md.on reg, mg.on reg', ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, e,e']
  exact L.exchange g hu hv h

theorem Buffered.compat [TensorExact C]
    {s : Sheet S X} (L : S.Laws) (hs : s.Valid)
    {Ξ : M.Sq s.w.pos} (h : M.PD Ξ)
    {D E : Degree (Sb X)} {q : ℝ}
    (md : Models s.reg (fun u => M.eval (s.g u) Ξ) D)
    (hd : D.hn.L2)
    (buff : s.Buffered Ξ E q) :
    D.Compat E q := by
  apply Buffer.compat hd buff
  intro c y k allow
  have hc := hs.col c
  obtain ⟨G,mg⟩ := has_room_model L hc h
  refine ⟨G,?_,?_,?_⟩
  · intro i
    exact climbs_room (a := s.inc) L h.psd md mg hc.monic _ (s.feed_inc c i)
  · intro i
    exact climbs_room (a := (s.col c).inc) L h.psd mg md hs.monic _ (s.inc_draw c i).symm
  have e : D.total = M.eval (s.g ⊤) Ξ := EReal.coe_eq_coe_iff.mp (by
    rw [Degree.coe_total, md.on (hs.reg_top L)])
  rw [mg.on allow.1,e,EReal.coe_le_coe_iff]
  exact allow.2
