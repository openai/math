module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Glass
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Vernal
public import OAI.NumberTheory.Langlands.LatticeModifications.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Quotes

/-!
# Activating the Wallet

At a Day appointment, realize at actual donor.
Same donor and unary pose as Inspector, width one.
Then Ward wages read in sync.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply KH Filter PIT
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {P : Pulp W}
  {I : Type} {U : UFrame I} {m : (P.seat.script.theme I).Records}
  {f : Face} {o : P.seat.Opals} {q : ℚ}

variable [Reamp.{0}]
variable [VelocityKit.{0}] [Serre.Available.{0}]

open Moray Wall Filigree Inspector

variable {D : Daylight S} {r : Reservoir} {c : Census}
    {d : Deck U} {j : ℕ} {g : Rise P.l Unit} {M : Pantry g}
    {K : Set S.clock.Color} {v : S.FanMap}


abbrev marquis (P : Pulp W) {D r c} (p : P.Pier D r c)
    (d : Deck U) (m : (P.seat.script.theme I).Records) (f : Face) (j : ℕ) (w : ℝ) :
    Theatre p.warrant U P.y :=
  ⟨P.t, P.face, f, j, d, P.realize m, w⟩


omit [VelocityKit] [Serre.Available] in
theorem capital [W.Equipped] [W.Installed] [Lander.PrintedKit] (P : Pulp W) :
    Capital P.seat.tailor W.shop :=
  let s := (W.silk_actual _ _).of_emb P.turn
  let k := (s.keyed P.seat.dress).key
  ⟨W.foundryReady, W.official, s.conductive _, k.shiny.toStaffed,
    Lander.PrintedKit.written k.shiny.toReady⟩

variable (p : P.Pier D r c)
  (ve : Vernal D (c.emblem P.l) p.warrant)
  (ok : P.Viable)
  (h : P.RankDeck f d m)
  (pu : P.Punch D r M K f j v o)

open Emolument

include ok h pu

omit [Reamp] in
theorem marquis_credentials {w : ℝ} (hw : 1 ≤ w) :
    let T := P.marquis p d m f j w
    T.SetUp ∧
    Campaign (M.district D v) D (c.emblem P.l) T.d T.venue T.F' T.f T.j K ∧
    (M.district D v).Paid (o:=P.out) T.d T.venue T.f T.j K (fun _ => o.visit P.turn) :=
  let watch : (P.marquis p d m f j w).Play :=
    (h.realize ok (.of_forall fun _ => hw)).watch _ ok.toFits
  ⟨watch.held pu.toCove,
    pu.toGate.campaign p.ignition.fuel watch.toBerth v,
    pu.paid watch.toBerth⟩

include ve

omit [Reamp] in
theorem spring_marquis {w : ℝ} (hw : 1 ≤ w) :
    (P.marquis p d m f j w).Spring (c.emblem P.l)
      (M.district D v) (M.rate D K) (o.visit P.turn) :=
  let ⟨setup,cam,paid⟩ := marquis_credentials p ok h pu hw
  ve.spring setup cam paid

theorem wallet [W.Equipped] [W.Installed] [Lander.PrintedKit]
    (hq : q ∈ Set.Ioo 0 (M.rate D K)) :
    Wallet P U m f o q := by
  have k := spring_marquis p ve ok h pu le_rfl
  have unit {x A n} (a : OrdMark (m.station U f) x A n) :
      ∀ᶠ i in U.f, let w := word (m i) (A i)
        ((P.realize m).station U f).unit n i =
          (W.bg.fuel S).ribbon w * P.t.unit W.bg.gears w := by
    filter_upwards [(k.badges (ord_realize a)).2] with i badge
    rw [← badge.1] at badge
    exact badge.2
  refine ⟨P.capital, h.ok.sound h.under.valid, ?_, ?_, ?_⟩
  · intro x A n a
    filter_upwards [h.unit_realize ok.toFits pu.slots a, unit a] with i e u
    dsimp only at u ⊢
    rw [e,u,mul_assoc]
  · intro z x A n a l
    filter_upwards [k.slots (ord_realize a), a.plain] with i ss pl
    by_cases e : z = 0
    · subst z
      rw [o.gem_zero]
      exact P.turn.injective
        (P.turn.app_bot.trans ((k.shown hq l).1 rfl i _).symm)
    have ne : (word (m i) (A i)).Nonempty := by
      have s : (A i).pay.slots.Nonempty :=
        (ss.trans pu.slots).symm ▸ Finset.singleton_nonempty j
      rw [KH.word, Tray.currencyWord, pl.base]
      exact (Finset.image_nonempty.mp s).image _
    exact ite_eq_right (not_or.mpr ⟨e, ne.ne_empty⟩)
  · intro z x A n a l
    refine ((k.shown hq l).2 (ord_realize a)).congr' ?_
    filter_upwards [unit a] with i eq
    let w := word (m i) (A i)
    change gap (P.turn (o z w)) (P.turn ((m i).plan w)) *
        (W.bg.fuel S).ribbon w / ((P.realize m).station U f).unit n i = _
    dsimp only at eq ⊢
    have rp := (W.bg.fuel S).ribbon_pos w
    erw [eq, P.turn.gap_app]
    dsimp only [w] at rp ⊢
    field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
