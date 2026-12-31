module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Prefix
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.KH.YearSync
import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury.CandelEnlarge
import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic

/-!
# Horizontal opal again, through literal foil wages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

set_option autoImplicit false
open PIT

open scoped Ac

private lemma through {B : Bench} {p q : Lamp B} {u : p.Shade q} (su : u.Sound)
    {h : Holder p} (g : h.Valid) {X Y : B.N} (f : Mor X Y)
    (sal : h.sal (⊤ : h.c.Cut X)) :
    u.Reduces (h.showCut (h.c.ev.map f).range) (q.eval.map f).range := by
  rw [← Mor.push_top, ← Mor.push_top]
  erw [g.map f sal, g.top]
  exact ((su.matches_top X).reduces su).push_p su f

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Custodian Lander

private lemma ready : h.plate.actor.Ready :=
  (h.charter.key _).shiny.toReady

lemma epi [Dust.ChartKit] (d : ℝ) {r : (m.script S).Record} {A : Tokens}
    (sound : r.Sound) (sub : A ⊆ r.tray.kit.tokens) (plain : A.Plain) :
    ((m.armor.eye (Cloud.normalize d)).eval.map (h.plate.actor.bill r A)).Epic := by
  obtain ⟨f,eq⟩ := (ready (h := h)).bill_split sound sub plain
  refine Mor.Epic.of_seq (f := (m.armor.eye (Cloud.normalize d)).eval.map f) ?_
  erw [←AF.map_seq, eq, AF.map_aid]
  exact (Mor.IsIso.aid _).epic

variable {y : ℕ → S.QuakeShape} {v : Emolument.Vigil h.tape U y}
    {o : I → Ribbon m.outpost S} {z : ℚ}
    {i : I} {A : Tokens} {n : Marker}

variable (o z)

private abbrev award (v : Emolument.Vigil h.tape U y) (i : I) (A : Tokens) :=
  (h.treasury (o i)).award (v.a.m i) z A

variable {o z} (zero : z = 0 → ∀ i w, o i 0 w = ⊥)
include zero

private lemma synced [PrintedKit] (r : Rolled v i A n) :
    Custodian.Sync (v.gear i).c.Cut
      ((v.gear i).c.ev.map (award o z v i A)).range
      (v.issue A.pay (foil v o z (v.year i) A.pay) i) := by
  apply h.tape.wrap (v.a.m i) (v.a.e i) r.tray
    (fun _ k => Custodian.Sync (v.gear i).c.Cut _ (proceed m.outpost k A.pay (o i z _)))
  let b : B.Opals S m.outpost.sys := o i
  have eq := award_sync h (v.a.e i) b z r.sound r.sub r.plain
  have ne := r.present
  rw [wordAt,r.plain.base] at ne
  have w : b.gem z (shade (v.a.m i) A.pay) = b z (shade (v.a.m i) A.pay) := by
    by_cases ez : z = 0
    · subst z
      exact (b.gem_zero _).trans (zero rfl i _).symm
    exact ite_eq_right (not_or.mpr ⟨ez,ne.ne_empty⟩)
  erw [w] at eq
  exact eq

theorem issuer [Dust.ChartKit] [PrintedKit] (u : Hues v) : Issuer v u o z := by
  intro i A n r su
  obtain ⟨_,_,bk⟩ := r.support
  let x := award o z v i A
  have low : (plateAt h v.a.m v.W o z).cut i A =
      (((h.plate.film.years (fun _ => v.W)).lamp v.a.m i).eval.map x).range :=
    let sound : (h.treasury (o i)).Sound := Backdrop.Opals.sound ..
    sound.high_eq ready (h.plate.views (fun _ => v.W) i) r.sound z r.sub r.plain
  have wide :
      (v.raw (foil v o z)).cut i A =
        (v.a.h i).showCut ((v.gear i).c.ev.map x).range :=
    congrArg (v.a.h i).showCut <| Custodian.Sync.eq <|
      (reseat_sync (g := v.gear i) r.seen.wire.symm _).trans (synced zero r).symm
  rw [inked,wide,low]
  exact through su bk.sleeve.valid x (bk.sal _)

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
