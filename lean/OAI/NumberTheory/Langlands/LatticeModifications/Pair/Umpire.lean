module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Duel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Screen
import OAI.NumberTheory.Langlands.Stock.Step.TightStep
import OAI.NumberTheory.Langlands.Occam
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankOps

/-!
# Bank stability under active finite tests
-/

@[expose] public noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Cuisine.Ridge

set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E]
  {F : AF S E}

structure Umpire (bank : Bank S) (A : Active F) : Prop where
  left {I : Type} [Finite I] {X Y : S} {B : I → S} {P}
      (α : (i : I) → Mor (F X) (F (B i))) (q : (i : I) → Sb (B i ⊗ₒ Y)) :
    (∀ i, bank (q i) 0) →
    F.sub P = screen (fun i => A.wr (α i) Y) (fun i => F.sub (q i)) →
    bank P 0
  right {I : Type} [Finite I] {X Y : S} {B : I → S} {P}
      (α : (i : I) → Mor (F Y) (F (B i))) (q : (i : I) → Sb (X ⊗ₒ B i)) :
    (∀ i, bank (q i) 0) →
    F.sub P = screen (fun i => A.wl X (α i)) (fun i => F.sub (q i)) →
    bank P 0

section

variable [Measured S]

def FullRelease (A : Active F) :=
  ∀ {I : Type} [Finite I] {X Y : I → S} (α : (i : I) → Mor (F (X i)) (F (Y i))),
    ∃ (D : S) (_ : len S D = 1) (u : IsoA (F (tUnit S)) (F D)),
      ∀ i, ∃ f, F.map f = A.openR u (α i)

omit [Measured S] in
private lemma screen_bank {bank : Bank S} (h : bank.Closed)
    {I : Type} [Finite I] {X Y : S} {B : I → S}
    (f : (i : I) → Mor Y (B i)) (q : (i : I) → Sb (X ⊗ₒ B i)) (ok : ∀ i, bank (q i) 0) :
    bank (screen (fun i => aid X ⊗ₐ f i) q) 0 := by
  classical
  suffices ∀ s : Finset I, bank (s.inf (fun i => (aid X ⊗ₐ f i).pull (q i))) 0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h.top X Y
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact h.inf (h.pull _ _ (ok a)) ih

variable {A : Active F} {bank : Bank S} (h : bank.Closed) (pad : bank.Padded)
  (rel : FullRelease A) (ex : F.Exact) (faith : F.Faithful)
include h pad rel ex faith

private lemma rightScreen {I : Type} [Finite I] {X Y : S} {B : I → S} {P}
    (α : (i : I) → Mor (F Y) (F (B i))) (q : (i : I) → Sb (X ⊗ₒ B i))
    (ok : ∀ i, bank (q i) 0)
    (eq : F.sub P = screen (fun i => A.wl X (α i)) (fun i => F.sub (q i))) :
    bank P 0 := by
  obtain ⟨D,lenD,u,r⟩ := rel α
  choose f hf using r
  suffices padR D P = screen (fun i => aid X ⊗ₐ f i) (fun i => padR D (q i)) by
    rw [← pad.pad D lenD,this]
    exact screen_bank h _ _ (fun i => (pad.pad D lenD).mpr (ok i))
  let k y := (A.addIso u (X ⊗ₒ y)).trans (F.iso (tAssoc X y D))
  have bat {y} (p : Sb (X ⊗ₒ y)) : F.sub (padR D p) = (k y).hom.push (F.sub p) := by
    rw [padR, ex.sub_push, pushed_battery A u ex, ← Mor.seq_push]
    rfl
  apply faith.sub_injective
  rw [sub_screen ex, bat, eq]
  refine push_screen (fun i => k (B i)) ?_ (fun i => (bat (q i)).symm)
  intro i
  rw [← A.wl_passive, hf]
  simp only [k, IsoA.trans_hom, AF.iso_hom, Mor.seq_assoc]
  rw [← open_slot]
  simp [Active.openR]

theorem umpire : Umpire bank A where
  right := rightScreen h pad rel ex faith
  left := by
    intro I _ X Y B P α q ok eq
    suffices ok : bank ((tBraid _ _).hom.push P) 0 by
      have := pad.swap ok
      rwa [← Mor.seq_push, tSymmetry, Mor.aid_push] at this
    refine rightScreen h pad rel ex faith α _ (fun i => pad.swap (ok i)) ?_
    rw [ex.sub_push, eq]
    exact push_screen (h := F.iso _) (fun i => F.iso (tBraid (B i) Y))
      (fun i => (A.wr_braid (α i) Y).symm)
      (fun i => (ex.sub_push _ _).symm)

end

open Emission

namespace Illum

variable {I : Type} {f : Starlight} {U : UFrame I}
variable [Serre.Available.{0}]

lemma echoUmpire (e : Echo U f.W) : Umpire (stepBank U (fun _ => f.H)) e.A := by
  have := e.lengths
  have h : Bank.Closed (stepBank U (fun _ => f.H)) :=
    ⟨fun _ _ => stepBank.top,stepBank.inf_zero,fun f g k => k.pull f g,stepBank.swap_pull⟩
  refine umpire h (stepBank.padded ..) ?_ e.scales.exact e.scales.faithful_one
  have t : e.stock.Tight (TFun.id _) := by
    apply e.step.tight (fun _ => f.t) (fun _ => f.tight)
    intro y r h
    let p := U.ranked (fun _ => f.H)
    have ok : p.ok (fun i => f.t (y i)) :=
      ⟨r,.of_forall fun i =>
        ((f.scale.len_eq _).symm.trans ((f.W.len_eq _).trans (h i))).le⟩
    exact ⟨p.obj _ ok, rfl⟩
  intro J _ X Y α
  let := Fintype.ofFinite J
  obtain ⟨B,u,b,_,g⟩ := t.spread α (Store.bank_top _) (fun _ => e.stock.stored.supports_top _)
  exact ⟨B,(e.scales.len_eq _).symm.trans ((e.stock.len_eq _).trans b),u,g⟩

end Illum

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
