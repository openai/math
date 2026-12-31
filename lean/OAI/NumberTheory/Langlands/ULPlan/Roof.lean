module

public import OAI.NumberTheory.Langlands.CatLimit
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.SbFactor

/-! # Lifting through good subcategories at a step -/

public section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] (P : ULPlan U C)
  (G : ∀ i, C i → Prop)
  (gs : ∀ i {X Y} (f : Mor X Y), f.Monic → G i Y → G i X)
  (gb : ∀ i {X Y}, G i X → G i Y → G i (bip X Y))
  {X Y : P.cat} (gx : ∀ i, G i (X.rep i)) (gy : ∀ i, G i (Y.rep i))

include gs gb gx gy

theorem roof_good (g : Mor X Y) :
    ∃ (W : P.cat) (s : ∀ i, Mor (W.rep i) (X.rep i)) (f : ∀ i, Mor (W.rep i) (Y.rep i)),
      (∀ i, G i (W.rep i)) ∧ (P.map W X s).IsIso ∧ P.map W X s ≫ₐ g = P.map W Y f := by
  obtain ⟨V,t,h,ut,eqn⟩ := P.roof g
  let a i := bip.lift (t i) (h i)
  let W := P.obj (fun i => (a i).range.obj)
    (P.ok_epic (fun i => (a i).factor) (fun i => (a i).factor_epic) (P.ok_rep V))
  let p := P.map V W fun i => (a i).factor
  have ep : p.Epic := P.map_epic _ _ (.of_forall fun i => (a i).factor_epic)
  let s i := (a i).range.incl ≫ₐ bip.fst
  let f i := (a i).range.incl ≫ₐ bip.snd
  have h₁ : p ≫ₐ P.map W X s = P.map V X t := by
    rw [← P.map_seq]
    apply congrArg
    funext i
    rw [← Mor.seq_assoc, Mor.factor_incl]
    exact bip.lift_fst ..
  have h₂ : p ≫ₐ P.map W Y f = P.map V Y h := by
    rw [← P.map_seq]
    apply congrArg
    funext i
    rw [← Mor.seq_assoc, Mor.factor_incl]
    exact bip.lift_snd ..
  rw [← h₁] at ut
  refine ⟨W,s,f,fun i => gs i _ (a i).range.incl_monic (gb i (gx i) (gy i)),
    ut.of_seq_right (ut.monic.of_seq.isIso ep), ep.cancel.mp ?_⟩
  rw [← Mor.seq_assoc,h₁,eqn,h₂]

theorem roofs_good {n : ℕ} (g : Fin n → Mor X Y) :
    ∃ (W : P.cat) (s : ∀ i, Mor (W.rep i) (X.rep i))
      (f : Fin n → ∀ i, Mor (W.rep i) (Y.rep i)),
      (∀ i, G i (W.rep i)) ∧ (P.map W X s).IsIso ∧
      ∀ j, P.map W X s ≫ₐ g j = P.map W Y (f j) := by
  induction n with
  | zero =>
    exact ⟨X,fun _ => aid _,Fin.elim0,gx,by rw [P.map_aid]; exact .aid _, fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨V,t,h,gv,ut,eh⟩ := ih fun j => g j.succ
    obtain ⟨W,s,f,gw,us,ef⟩ := P.roof_good G gs gb gv gy (P.map V X t ≫ₐ g 0)
    refine ⟨W,fun i => s i ≫ₐ t i, Fin.cases f (fun j i => s i ≫ₐ h j i), gw, ?_⟩
    rw [P.map_seq W V X]
    refine ⟨us.seq ut, ?_⟩
    intro j
    rw [Mor.seq_assoc]
    cases j using Fin.cases with
    | zero => exact ef
    | succ j =>
      rw [eh]
      exact (P.map_seq ..).symm

end OAI.NumberTheory.Langlands.ULPlan
