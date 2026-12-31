module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Steps
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Goldwork

/-! # Upgrading beaten edges to relays -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply FullTest Licence Pair.Illum
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {m : Seal.Mode} {Y : Mint P.heart}
variable [Gear.Gels] {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
         {e : P.Extension} {z : P.Sibling m e}

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

theorem relay_strict
    (amber : ∀ {j x}, (roll P π).live j x → Amber P false (stamp P j x.val))
    (w : P.Monitor s Y π z)
    {x y} (h : Beaten P π x y) : Nonempty (Relay false (wide w y) (wide w x)) := by
  obtain ⟨width,f,iso,g,-,-,foil,step⟩ := h
  have gel := (Gear.Gels.peer (B := Y.metal.C)
    (asIso ((stock P π).test.gen.map f))).pre (Gear.ofMap w.view)
  exact Relay.of_foil _ _ width (foil.rank_eq P.v.mask)
    (relay_live_of_width width) (fun _ => amber) (fun _ => amber)
    (fun j => (roll P π).map j f)
    (fun j => g.wl (P.bill.context (P.key j)).sheet.box)
    step _ gel (fun j h => (w.frame.vertex j).naturality f h _)

theorem relay_loose
    (a : PairL P s π) (w : LooseWatch P Y s π z)
    {x y} (live : ∀ j, (rollL P π).live j x → (rollL P π).live j y)
    (h : BeatenL P π x y) :
    Nonempty (Relay true (wider w y) (wider w x)) := by
  obtain ⟨width,f,iso,g,-,-,foil,step⟩ := h
  have gel := (Gear.Gels.peer (B := Y.metal.C)
    (asIso ((stock P π).testL.gen.map f))).pre (Gear.ofMap w.view)
  have amber (j) {t} (h : (rollL P π).live j t) : Amber P true (stamp P j t.val) :=
    .of_loose (a.glint j t h)
  exact Relay.of_foil _ _ width (foil.rank_eq P.v.mask)
    live (fun j => amber j) (fun j => amber j)
    (fun j => (rollL P π).map j f)
    (fun j => g.wl (P.bill.context (P.key j)).sheet.box)
    step _ gel (fun j h => (w.frame.vertex j).naturality f h _)

theorem relay_pad
    (a : PairL P s π) (w : LooseWatch P Y s π z)
    (x : (stock P π).PacketL) :
    ∃ y, Nonempty (Relay true (wider w (Stock.wider y)) (wider w x)) := by
  obtain ⟨y,p⟩ := a.pad x
  refine ⟨y, relay_loose a w ?_ p⟩
  intro j h
  have l : (roll P π).live j y := relay_live_of_width p.1 j h.1
  rw [← a.restrict] at l
  exact l

theorem relay_span
    (amber : ∀ {j x}, (roll P π).live j x → Amber P false (stamp P j x.val))
    (w : P.Monitor s Y π z)
    {x y t} (f : Beaten P π x t) (g : Beaten P π y t) :
    Nonempty (Relay false (wide w y) (wide w x)) := by
  obtain ⟨r⟩ := relay_strict amber w f
  obtain ⟨s⟩ := relay_strict amber w g
  exact ⟨(s.reverse (relay_live_of_width g.1.symm)).trans r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
