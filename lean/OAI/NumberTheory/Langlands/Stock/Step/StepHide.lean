module

public import OAI.NumberTheory.Langlands.Stock.Step.StepPack
public import OAI.NumberTheory.Langlands.Stock.Step
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Stepping stock amplifier: hide maps
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Stock.Step

open scoped Ac

open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {H : Ac.{0}} [Abel H] [Measured H]
  [Tensor H] [TensorMeasured H] [Serre.Available.{0}]
  {S : Store.{0}} {B : ChartBook S} {K : PackOn B H}

local notation "P" => U.ranked (fun _ => H)
local notation "w" => WireSys.ofCategory H
local notation "u" => WireSys.ofCategory (ULPlan.cat P)
local notation "L" => K.after (U.rankedDiagT H)

variable {W : Stock H S} [W.Sound] {h : ∀ _ : I, W.F.Scales 1}
  (R : Step U (fun _ => W) h) (A : (WireSys.ofCategory H).Amplifier K W.sys)

local notation "Q" => U.ranked (fun _ => W.C)

def closeSeq (a : B.Chart) (X : (P).cat) (p : ∀ i, Sb (((L).bat a ⊗ₒ X).rep i)) :
    Sb (R.stock.F X) :=
  (Q).sub (R.stock.F X) (fun i => A.close a (p i))

omit [Serre.Available] in
private theorem close_rk (a : B.Chart) (X : H) (p : Sb (K.bat a ⊗ₒ X)) :
    (len W.C).sb (A.close a p) = (len H).sb p := by
  have e := (W.port.rk_tag (A.close a p)).symm.trans (A.rk_close a p)
  rw [Sound.unit, div_one] at e
  exact e

variable (a : B.Chart)

theorem closeSeq_len (X : (P).cat) (p : ∀ i, Sb (((L).bat a ⊗ₒ X).rep i)) :
    (len (Q).cat).sb (R.closeSeq A a X p) =
      (len (P).cat).sb ((P).sub ((L).bat a ⊗ₒ X) p) :=
  tendsto_nhds_unique
    (((U.ranked_transfers _).sb (R.stock.F X) (fun i => A.close a (p i))).congr
      (fun i => close_rk A a (X.rep i) (p i)))
    ((U.ranked_transfers _).sb ((L).bat a ⊗ₒ X) p)

omit [W.Sound] in
theorem closeSeq_sup (X : (P).cat) (p q : ∀ i, Sb (((L).bat a ⊗ₒ X).rep i)) :
    R.closeSeq A a X (fun i => p i ⊔ q i) =
      R.closeSeq A a X p ⊔ R.closeSeq A a X q := by
  unfold closeSeq
  rw [← ULPlan.sub_sup]
  exact (Q).sub_congr _ fun i => A.close_sup a (p i) (q i)

theorem closeSeq_le (X : (P).cat) (p q : ∀ i, Sb (((L).bat a ⊗ₒ X).rep i))
    (m : (P).sub ((L).bat a ⊗ₒ X) p ≤ (P).sub ((L).bat a ⊗ₒ X) q) :
    R.closeSeq A a X p ≤ R.closeSeq A a X q := by
  apply sup_eq_right.mp
  symm
  apply (len_faithful (Q).cat).sb_eq le_sup_right
  rw [← closeSeq_sup, closeSeq_len, closeSeq_len, ULPlan.sub_sup, sup_eq_right.mpr m]

def shut (X : (P).cat) (s : Sb ((L).bat a ⊗ₒ X)) : Sb (R.stock.F X) :=
  R.closeSeq A a X (((P).sub_surjective _ s).choose)

theorem shut_sub (X : (P).cat) (p : ∀ i, Sb (((L).bat a ⊗ₒ X).rep i)) :
    R.shut A a X ((P).sub ((L).bat a ⊗ₒ X) p) =
      (Q).sub (R.stock.F X) (fun i => A.close a (p i)) := by
  have e := ((P).sub_surjective _ ((P).sub ((L).bat a ⊗ₒ X) p)).choose_spec
  exact le_antisymm (R.closeSeq_le A a X _ p e.le) (R.closeSeq_le A a X p _ e.ge)

theorem shut_push (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (s : Sb ((L).bat a ⊗ₒ X)) :
    R.shut A a Y (((L).bat a ◁ₐ (P).map X Y f).push s) =
      (R.stock.F.map ((P).map X Y f)).push (R.shut A a X s) := by
  obtain ⟨p,rfl⟩ := (P).sub_surjective _ s
  rw [← ULPlan.map_whiskerLeft, ← ULPlan.sub_push, shut_sub, shut_sub,
      R.map X Y f, ← ULPlan.sub_push]
  exact (Q).sub_congr _ (fun i => A.close_map a (f i) (p i))

theorem shut_pull (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (s : Sb ((L).bat a ⊗ₒ Y)) :
    R.shut A a X (((L).bat a ◁ₐ (P).map X Y f).pull s) =
      (R.stock.F.map ((P).map X Y f)).pull (R.shut A a Y s) := by
  obtain ⟨p,rfl⟩ := (P).sub_surjective _ s
  rw [← ULPlan.map_whiskerLeft, ← ULPlan.sub_pull, shut_sub, shut_sub,
      R.map X Y f, ← ULPlan.sub_pull]
  exact (Q).sub_congr _ (fun i => A.close_pre a (f i) (p i))

theorem shut_cyl (X Y : (P).cat)
    (s : Sb ((L).bat a ⊗ₒ X)) :
    R.shut A a (X ⊗ₒ Y) ((u).ten.cyl12 Y s) =
      R.stock.port.cyl Y (R.shut A a X s) := by
  obtain ⟨p,rfl⟩ := (P).sub_surjective _ s
  rw [cyl12_sub_ranked, shut_sub, shut_sub]
  exact ((Q).sub_congr _ (fun i => A.close_cyl12 a (Y.rep i) (p i))).trans
    (R.cyl_sub X Y _).symm

include A in
omit [W.Sound] in
theorem amp_small : (L).Small (u).mass := by
  intro b
  rw [WireSys.mass_ofCategory]
  exact ((U.rankedDiag_scales H).len_eq (K.bat b)).trans
    ((WireSys.mass_ofCategory ..).symm.trans (A.small b))

def ampHide :
    ((u).spectate ((L).bat a) (amp_small A a)).Emb R.stock.sys where
  app := R.shut A a _
  app_top {X} := by
    change R.shut A a X ⊤ = ⊤
    rw [← (P).sub_top, shut_sub, ← (Q).sub_top]
    exact (Q).sub_congr _ fun _ => A.close_top a
  app_bot {X} := by
    change R.shut A a X ⊥ = ⊥
    rw [← (P).sub_bot, shut_sub, ← (Q).sub_bot]
    exact (Q).sub_congr _ fun _ => A.close_bot a
  app_sup {X} s t := by
    change Sb ((L).bat a ⊗ₒ X) at s t
    obtain ⟨p,rfl⟩ := (P).sub_surjective _ s
    obtain ⟨q,rfl⟩ := (P).sub_surjective _ t
    rw [← ULPlan.sub_sup, shut_sub, shut_sub, shut_sub, ← ULPlan.sub_sup]
    exact (Q).sub_congr _ fun i => A.close_sup a (p i) (q i)
  app_inf {X} s t := by
    change Sb ((L).bat a ⊗ₒ X) at s t
    obtain ⟨p,rfl⟩ := (P).sub_surjective _ s
    obtain ⟨q,rfl⟩ := (P).sub_surjective _ t
    rw [← ULPlan.sub_inf, shut_sub, shut_sub, shut_sub, ← ULPlan.sub_inf]
    exact (Q).sub_congr _ fun i => A.close_inf a (p i) (q i)
  app_map := all_map ((u).spectate _ (amp_small A a)).toPP R.stock.sys.toPP _ (R.shut_push A a)
  app_pre := all_pre ((u).spectate _ (amp_small A a)).toPP R.stock.sys.toPP _ (R.shut_pull A a)
  app_cyl Y {X} p := R.shut_cyl A a X Y p
  rk_app {X} s := by
    change Sb ((L).bat a ⊗ₒ X) at s
    change (len (Q).cat).sb (R.shut A a X s) / R.stock.port.W = (len (P).cat).sb s
    obtain ⟨p,rfl⟩ := (P).sub_surjective _ s
    rw [Sound.unit, div_one, shut_sub]
    exact R.closeSeq_len A a X p

end OAI.NumberTheory.Langlands.Stock.Step
