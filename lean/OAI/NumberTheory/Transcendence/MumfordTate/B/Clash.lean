module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.Cost
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame

/-!
# The packet clash

Count one copy of each ε-grid point on each sheet. The good grid
even splits *exactly* into the required batches; while terminalizing
we allow ourselves a constant-factor increase in count to reconstruct
the ε coefficients. Growth allowances have already been fixed
when the degree parameter is taken large.

Combines the arithmetic, analytic and sensor interfaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves L Trigger Deep Compiler Tensor.Sensor Filter
open Fintype

variable {T F U : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U]
  {C : Core T F} {p : ℕ} [Fact p.Prime]
  {P : Plan T F U}

variable {A copies k m : ℕ} {G cost K : ℝ}

namespace Tag

abbrev Sheets (tag : Tag C p m) := C.Sheet tag.A

lemma anchor_away (C : Core T F) :
    C.line.d.eval₂ (algebraMap ℚ ℂ) C.anchor ≠ 0 :=
  fun h => C.anchor.prop ((C.line.mem_poles ..).mpr h)

lemma card_sheets (tag : Tag C p m) :
    card tag.Sheets = tag.A.deg :=
  tag.A.card_fiber (anchor_away C)

lemma has_frame (tag : Tag C p m) : Nonempty (tag.A.Frame tag.Sheets) :=
  ⟨tag.A.frame.reindex (Fintype.equivFinOfCardEq tag.card_sheets).symm⟩

variable {tag : Tag C p m} [DecidableEq tag.Sheets]
  {fr : tag.A.Frame tag.Sheets}
  {X : Charts C (p^m) tag.Sheets}

lemma slot_lifts (fair : tag.Fair G)
    (whole : Whole tag.mark fr (Equiv.refl _) X) :
    Slot.Lifts G 0 X tag.d := by
  refine ⟨fun q i => ?_, fun i j => ?_⟩
  · induction q using Path.Homotopic.Quotient.ind with
    | _ q => exact (fair.along (whole.move q i)).symm
  · rw [whole.label]
    exact fair.lifts i j

lemma physical (whole : Whole tag.mark fr (Equiv.refl _) X)
    (z : T → ℂ) (sc : Script T F) (a : ℕ → ℂ) (k : ℕ) (tape : Tape ℂ) (y x) :
    RCost.physical fr (Equiv.refl _) m * cut y x (X.raw 0 z sc a k tape m) =
      cut y x (X.physical 0 z sc a k tape m) * RCost.physical fr (Equiv.refl _) m := by
  rw [Charts.physical_eq, warped, ← warp_eq_kron, cut_warp,
    Matrix.mul_assoc, whole.back, Matrix.mul_one, whole.forward]

end Tag

namespace Plan
variable {N : ℝ} {tape : Tape qbar}

section
variable {tag : Tag C p m} [DecidableEq tag.Sheets]
  {fr : tag.A.Frame tag.Sheets}
  {X : Charts C (p^m) tag.Sheets}

/-- The two archimedean estimates give a conflict at one embedding. -/
theorem encounter
    (hd : card T = card U + 2)
    (hk : 0 < k) (ha : P.cost ≤ A)
    (fair : tag.Fair A)
    (good : tag.Good P.W k N)
    (term : tag.Terminal P.W A k (P.fence k) N)
    (whole : Whole tag.mark fr (Equiv.refl _) X)
    (hr : P.Room k m copies)
    (tests : ∀ idle : ℕ, 0 < idle → idle ≤ Real.exp (A * (m : ℝ)) →
      ∃ g, Tests C A cost copies P.script tape K k C.exponent N m idle g) :
    ∃ idle : ℕ, tag.A.deg = idle*k ∧
    ∃ g : Game (cost * m) cost,
      Facing (RCost.physical fr (Equiv.refl _) m) (RCost.physical fr (Equiv.refl _) m)
        g copies (fee T F cost k m idle) (K*m) ((1+(A:ℝ))*m)
        (fun a => tape.here.gate m P.len (RCost.stations (P.raws k tag fr) a)) := by
  obtain ⟨σ,hne,bound,idle,hdeg,e,res⟩ := good
  have hi : 0 < idle := Nat.pos_of_ne_zero fun h =>
    fair.regular.2 (by rw [hdeg,h,zero_mul])
  have hi' : idle ≤ tag.A.deg := hdeg.symm ▸ Nat.le_mul_of_pos_right _ hk
  obtain ⟨g,hg⟩ := tests idle hi ((Nat.cast_le.mpr hi').trans fair.size)
  have hs : card tag.Sheets ≤ Real.exp (A * (m : ℝ)) := by rw [tag.card_sheets]; exact fair.size
  have ht (w : ℕ) (hw : w ≤ P.fence k) (r : ℂ)
      (hb : ∀ i, ‖P.W.grid w tag.b r i‖ ≤ Real.exp (m/N)) :
      Test A cost copies P.script tape K k m idle g X (fun _ => tag.d) (P.W.grid w tag.b r) := by
    refine hg hs X whole.valid whole.tame ?_ _ _ (fun _ => Tag.slot_lifts fair whole) hb
    rw [tag.card_sheets, hdeg, mul_left_comm, mul_comm A, mul_assoc]
    exact Nat.mul_le_mul_left _ ((P.grid_budget hw hd).trans (Nat.mul_le_mul_right _ ha))
  refine ⟨idle,hdeg,g,?_⟩
  unfold raws
  rw [supply_raw, whole.station]
  refine P.facing _ _ _ _ _ (Nat.cast_nonneg _) hs (RCost.sheetG fr _ m) hr hne ?_
    (fun a => convoy fun i =>
      X.physical 0 (P.W.grid (P.fence k) tag.b 1 i) P.script a k tape.here m)
    ?_ ?_
  · unfold platformGate
    exact hot_convoy ((ht _ P.le_fence _ bound).good
      ⟨_,_,_,_,e,(card_fin idle).ge,e.injective,res⟩)
  · refine cold_convoy fun a ha => (ht _ le_rfl _ term.bound).terminal
      (algebraMap qbar ℂ) a ha ?_ (fun i s => term.close (i,s)) term.thin
    intro i q s
    induction q using Path.Homotopic.Quotient.ind with
    | _ q => exact (fair.nodes_along _ _ _ (whole.move q s)).symm
  · intro a
    exact convoy_jacket fun _ => Tag.physical whole _ _ _ _ _

end

omit [DecidableEq T] [DecidableEq F] [DecidableEq U] in
lemma pool_to_fee (hc : 0 < cost) (hn : 0 < copies) (idle) :
    (copies : ℝ) * ((1 / ((P.cost : ℝ) * cost * copies)) * P.pool k m idle) =
      fee T F cost k m idle := by
  have hp := P.cost_pos
  unfold pool fee
  field_simp

variable {flavor : Flavor p C.line} {bad : Set ℕ} {Ht : ℝ}

/-- Arithmetic backing. We set the rank coefficient before learning
the height constant, so we can do this at exactly the encounter fee. -/
theorem backing [HeightEstimate] [RCost.Supply]
    (hd : card T = card U + 2)
    (decays : Decaying p C) (vertical : Vertical p C.toBase flavor)
    (hbad : bad.Finite) (hG : 2 ≤ G)
    (ht : tape.Special C.a Ht)
    (hc : 0 < cost) (hn : 0 < copies) :
    ∃ H : ℝ, 1 ≤ H ∧
    ∀ (k : ℕ) [NeZero (P.depth k)], 0 < k → ∀ c : ℕ, 1 ≤ c →
    ∀ᶠ m : ℕ in atTop,
      ∀ (N : ℝ) (tag : Tag C p m) g,
        P.Trial flavor bad G k c N tag g →
      ∀ [DecidableEq tag.Sheets] (fr : tag.A.Frame tag.Sheets) X,
        Whole tag.mark fr (Equiv.refl _) X →
      ∀ idle, tag.A.deg = idle*k →
        ∃ rank, copies * rank = fee T F cost k m idle ∧
          Backed (RCost.physical fr (Equiv.refl _) m) (RCost.physical fr (Equiv.refl _) m)
            rank (H*m)
            (fun a => tape.here.gate m P.len (RCost.stations (P.raws k tag fr) a)) := by
  have ctr (i j) : RCost.GQ (tape.here.center i j) := by
    obtain ⟨n,hn,-,h⟩ := ht.cleared
    exact ⟨n,hn,Arith.mem_gaussian.mpr (h _ _)⟩
  have anchor : RCost.GQ C.anchor := by
    simpa [Tape.here, Tape.map, ht.start, Base.anchor] using ctr 0 0
  obtain ⟨ρ,hρ,-,h⟩ := RCost.Supply.spec C.line C.anchor anchor (Tag.anchor_away C)
    tape.here P.len (fun i _ j _ => ctr i j)
    (1/((P.cost : ℝ)*cost*copies)) (by have := P.cost_pos; positivity)
  obtain ⟨B,hB,hb⟩ := HeightEstimate.estimate C p P hd flavor decays vertical bad hbad G hG
    tape.here ht.size_pos ρ hρ
  obtain ⟨H,hH,h⟩ := h B hB
  refine ⟨H,hH,fun k _ hk c hxc => ?_⟩
  filter_upwards [h, hb k hk c hxc] with m hm hb
  intro N tag g pack _ fr X whole idle hi
  obtain ⟨d,pr,du,hbounds⟩ := hb N tag g pack _ fr _ _ whole idle hi
  exact ⟨_, pool_to_fee hc hn _, Backed.of_supply
    (hm tag.A tag.Sheets _ _ fr (Equiv.refl _) _ (P.raws k tag fr) _ _ _ _ hbounds)⟩

theorem no_trial [HeightEstimate] [RCost.Supply] [WholeTheorem]
    (hd : card T = card U + 2)
    (decays : Decaying p C) (vertical : Vertical p C.toBase flavor)
    (hbad : bad.Finite) (hG : 2 ≤ G)
    (prod : Produces C A cost Ht copies P.script tape)
    (ha : P.cost ≤ A) (ha' : G ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero (P.depth k)], 0 < k → ∀ c : ℕ, 1 ≤ c →
    ∃ N : ℝ, 0 < N ∧
      ∀ᶠ m : ℕ in atTop, ∀ (tag : Tag C p m) g,
        ¬ P.Trial flavor bad G k c N tag g := by
  have hc : 0 < cost := lt_of_lt_of_le zero_lt_one prod.cost_ge
  obtain ⟨H,hH,hb⟩ := backing (P := P) hd decays vertical hbad hG prod.special hc prod.copies_pos
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  let prec := cost * (cost + H) + 2*H + 6*(1+(A:ℝ))
  have hk : 1 ≤ prec := by
    have : 0 ≤ cost * (cost + H) := by positivity
    unfold prec
    linarith [(A.cast_nonneg : 0 ≤ (A:ℝ))]
  filter_upwards [prod.game prec hk] with k hg
  intro _ hk c hxc
  obtain ⟨N,hN,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and (hg C.exponent)).exists
  refine ⟨N,hN,?_⟩
  filter_upwards [P.room k hk copies, hb k hk c hxc, hg] with m hr hb hg
  intro tag cloud pack
  classical
  obtain ⟨fr⟩ := tag.has_frame
  obtain ⟨X,hX⟩ := WholeTheorem.charts tag.mark fr (Equiv.refl _)
  obtain ⟨idle,hi,game,facing⟩ := encounter hd hk ha
    (pack.fair.mono ha') pack.good
    (pack.terminal.mono hk (by linarith) ha') hX hr hg
  obtain ⟨rank,hrank,backed⟩ := hb N tag cloud pack fr X hX idle hi
  exact facing.clash backed (by positivity) hc.le
    (by unfold fee; positivity) (by positivity) hrank.le
    (by unfold prec; exact (by ring : _ = _).le)

end Plan

theorem PacketImpossible.assemblyStep
    [Trigger.Claim] [WholeTheorem] [HeightEstimate] [RCost.Supply] :
    PacketImpossible := by
  constructor
  intro T U F _ _ _ _ _ _ C p hp W flavor decays hd _ vertical packs
  obtain ⟨bad,G,hbad,hG,hpk⟩ := packs
  have : Nonempty T := card_pos_iff.mp (by omega)
  obtain ⟨sc,hsc⟩ := Claim.script C
  let P : Plan T F U := ⟨W,sc⟩
  obtain ⟨a,ha⟩ := exists_nat_gt G
  let A := max P.cost a
  have ha' : G ≤ A := ha.le.trans (Nat.cast_le.mpr (le_max_right ..))
  obtain ⟨cost,H,copies,tape,prod⟩ := hsc A (by exact_mod_cast hG.trans ha')
  have h := Plan.no_trial (P := P) hd decays vertical hbad hG prod (le_max_left ..) ha'
  obtain ⟨k,hpk,hk,h⟩ := (hpk.and_eventually ((eventually_gt_atTop 0).and h)).exists
  let : NeZero (P.depth k) := ⟨(P.depth_pos hk).ne'⟩
  obtain ⟨c,hc,hpk⟩ := hpk (P.fence k) (P.depth k)
  obtain ⟨N,hN,h⟩ := h hk c hc
  obtain ⟨m,⟨tag,g,pk⟩,h⟩ := ((hpk N hN).and_eventually h).exists
  exact h tag g pk

end OAI.NumberTheory.Transcendence.MumfordTate.B
