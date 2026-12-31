module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TurnSignal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Semaphore.SunShot
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
Solar signals: ordinary price assay clears a Sun
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Sun

open CategoryTheory.Langlands

open Semaphore Track Supply Tariff Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I}
    (a : Sun M) (v : Viewer M)

abbrev egg := Pulse.coin a.pulse v

private theorem slide {N : Ac.{0}} [Tensor N]
    (f : Mor (tUnit N) (tUnit N)) (X) :
    (tRUnit X).inv ≫ₐ X ◁ₐ f ≫ₐ (tRUnit X).hom =
      (tLUnit X).inv ≫ₐ f ▷ₐ X ≫ₐ (tLUnit X).hom := by
  rw [← (tLUnit X).hom_isIso.cancel_left,IsoA.hom_inv_seq,
    ← tBraid_tRUnit,Mor.seq_assoc,IsoA.hom_inv_seq]
  rw [← Mor.seq_assoc,← tBraid_nat,Mor.seq_assoc]

local notation "Ø" => (fun _ : I => (∅ : Tokens))

theorem kick (A : I → Tokens) :
    insertMap v.lamp A A (a.egg v) = fun i => a.acts v i _ := by
  funext i
  unfold insertMap put egg Pulse.coin pulse scalarPulse active acts
  erw [Active.wl_seq,Active.wl_passive,Active.wl_passive,Mor.seq_assoc,
    ← AF.map_seq,(M.runit _ _).2.2,← AF.map_seq,← AF.map_seq,slide,Bench.Eye.map_passive]

private theorem add_empty (A : I → Tokens) : addenda A Ø = A := by
  funext i; exact Finset.union_empty _

variable {s : Station I}

private theorem earn {P Q : Plate v.lamp} {x}
    (h : OrdLE s x (a.image v P) Q) :
    CoinEarn s x P Q (a.egg v) := by
  intro A m o _ _
  change Ble s v.lamp m
    (fun i => (insertMap v.lamp A (addenda A Ø) (a.egg v) i).push (P.cut i (A i)))
    (bar _ (addenda A Ø) Q)
  rw [add_empty, kick]
  exact h _ _ o

private theorem auth : Auth s Ø (plainPaper M Ø) :=
  plainAuth M (.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim)

private theorem eqn : ∀ᶠ i in s.U.f,
    a.egg v i = a.egg v i ≫ₐ (plainPaper M Ø i).map ∅ :=
  .of_forall fun i => by unfold plainPaper; erw [Slip.penny_map,Mor.seq_aid]

private theorem lane (d : D) : Lane s (.pure d) Ø :=
  ⟨le_rfl,⟨Approaches.const (fun _ _ => rfl),.of_forall fun _ => Tokens.width_empty⟩,
    .empty,⟨Buffered.empty,.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim⟩⟩

variable [AddCommGroup D] [Serre.Available.{0}] {o : Office M D} {k : Kite.Provider M}
    {n : Heading D ι} {d : D} {kill : Bool}

private theorem signal (w : Outpost s o.duo n k) (p : a.Pays s n o d kill) :
    Signal s o.duo n (.pure d) (a.egg o.toViewer) := by
  refine via auth (a.eqn o.toViewer) w (lane d) p.raises (fun t j => a.earn _ (p.sends t j)) ?_
  intro x b l l' A m h _ _
  have t : n.live x (b+d) := add_zero x ▸ l'
  change Sharp s m (insertMap o.lamp A (addenda A Ø) (a.egg o.toViewer)) _ _
    (bar _ (addenda A Ø) _) (bar _ (addenda A Ø) _)
  erw [add_empty,kick]
  refine ⟨p.mono l t _ _ h,?_⟩
  convert p.epi l t _ _ h using 1
  · rfl
  · funext; exact sup_comm ..

private theorem block (w : Outpost s o.duo n k) (p : a.Pays s n o d kill) (e : kill = true) :
    o.Pays s s.Open true ⟨.text M Ø,0⟩ (Pulse.shot a.pulse) where
  nonneg := le_rfl
  raises x b z := by rw [Entry.width_zero,Entry.yaw_zero,add_zero,add_zero]; exact z
  pay {x b} z A m h u _ := by
    dsimp only
    intro j r t vr vt
    rw [Entry.yaw_zero,add_zero,Bool.or_true]
    have kill : OrdLE s x (a.image o.toViewer (o.duo.cut b j)) (o.duo.lo b) := by
      cases j
      · exact p.kills z e
      intro _ _ m
      exact ((w.rates.low z _ _ m).along_push _).routed (p.kills z e _ _ m)
    have f : Fits s A m Ø := ⟨.of_forall fun _ => Finset.disjoint_empty_right _,
      .of_forall fun _ => Kit.empty_before _ _⟩
    refine shot_pay a.pulse o.toViewer w.full _ _ f.disj ?_ r t vr vt
    have white : s.F.White (x+0) := by rw [add_zero]; exact h.white
    have y : Protected s k (x+0) (o.duo.lo b) := by rw [add_zero]; exact w.protect z _
    intro _ _
    exact Semaphore.earn w.toAnchor ((lane d).extra) auth (a.eqn _) white
      (w.protect z _) y (a.earn _ kill) ⟨h,u⟩ f

theorem emits (w : Outpost s o.duo n k) (p : a.Pays s n o d kill) :
    a.Emits s.U (o.orders s s.Open n) d kill where
  pulse := (a.signal w p).pulses a.pulse w.full
  kill e := by
    change o.Pays s s.Open true 1 a.shot
    have g {u v : Batch M.N} {f : Shot M u} {h : Shot M v} (r : u = v)
        (x : HEq f h) :
        o.Pays s s.Open true ⟨v,0⟩ h → o.Pays s s.Open true ⟨u,0⟩ f := by
      subst v; rw [eq_of_heq x]; exact id
    exact g (Batch.text_empty M).symm a.heq_shot (a.block w p e)

end Sun

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
