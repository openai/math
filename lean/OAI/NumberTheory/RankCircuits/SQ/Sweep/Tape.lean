/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Offset

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)
variable [Soundness]

def face (i) := q.rail (q.wall_mark i) (q.wall_ok i)

abbrev Card (i) := (z.X (q.s i)).Flag
abbrev Store (i) := (k.screen (q.s i)).Flag

variable {B : NSA.Obj.{0}} [Testable B]

section
variable (i : I)

abbrev best (X : (z.X (q.s i)).Sub) (M : (k.screen (q.s i)).Sub) :=
  (k.cog (q.good_f i)).Best (k.read (q.s i) X) M

/-- Variant of `Correction.Wheel.schedule` with external-to-the-chain
parameters (the legal family needed for Varying Flags). -/
theorem stores (T : B → q.Card i) (grid : ∀ b, (T b).On (q.face i).grid)
    (l : Legal T) :
    ∃ M : B → q.Store i,
      Legal M ∧ (∀ b, (M b).On (q.face i).grid) ∧
      ∀ b t, q.best i ((T b).cut t) ((M b).cut t) := by
  let r := q.face i
  let s := r.grid
  let score t := - t / q.η
  have small (p) : k.f.Mod (score (s.right p)) := by
    unfold score; xtrop +zetaDelta only [r.right_in p,q.wall_ok i,q.fine]
  have smG p : z.G.Mod (score (s.right p)) := by xtrop only [small p]
  let d p := z.G.res (score (s.right p))
  have ld : Legal d := Scale.legal_res_of_mod (by legal) smG
  have shift (p v) (lt : s.right p < s.right v) : d v + 1 ≤ d p := by
    have sep := Grain.le_left (s.right_mem p) lt
    rw [r.left] at sep
    have step : score (s.right v) + 1 ≤ score (s.right p) := by
      unfold score; xtrop +zetaDelta only [sep,q.fine]
    unfold d; xrtrop only [smG p,smG v,step]
  let A b p := k.read (q.s i) ((T b).cut (s.right p))
  let w := k.cog (q.good_f i)
  obtain ⟨N₀,l₀,h₀⟩ := w.choose_pinned (fun x : B ×ᵢ s.cell => d (isnd x))
    (fun x => A (ifst x) (isnd x)) (by legal) (by legal)
  let N b p := N₀ (ipair b p)
  have pin b p : w.Pinned (d p) (A b p) (N b p) := by simpa using h₀ (ipair b p)
  let K b p v := if s.right p ≤ s.right v then N b v else ⊥
  let close b p := Sub.join (K b p)
  have nested b : Flag.Nested (close b) := by
    intro p v h
    refine Sub.join_mono (fun j => ?_)
    by_cases e : s.right v ≤ s.right j
    · simp [e,h.le.trans e]
    · simp [e]
  refine ⟨fun b => Flag.steps s (close b) (nested b),by legal,
    fun _ => Flag.steps_on ..,fun b t => ?_⟩
  rcases s.cases t with lo|hi|⟨p,hp⟩
  · rw [(grid b).low lo,(Flag.steps_on ..).low lo]
    exact (sound_top (q.good_f i)).best
  · rw [(grid b).high hi,(Flag.steps_on ..).high hi]
    exact (sound_bot (q.good_f i)).best
  rw [(grid b).cell hp,Flag.steps_cell s _ hp]
  have opt := (pin b p).best (by unfold d; xrtrop only [small p])
  refine opt.congr ?_
  have sm : z.roof.h.Small s.cell := r.small_cell
    (by xtrop only [q.wall_ok i]) (by xtrop only [q.fine])
  have a : (N b p).leak (close b p) = 0 :=
    Sub.leak_eq_zero.mpr ((show N b p ≤ K b p p by simp [K]).trans (Sub.le_join _ p))
  have bnd : z.roof.h.Tiny (Scale.sum (fun v => (K b p v).leak (N b p))) := by
    vfocus_sum; intro v
    unfold K; split
    next h =>
      rcases h.eq_or_lt with e | lt
      · rw [s.right_injective e,Sub.leak_self]; rtrop
      · exact (pin b v).ordered (pin b p)
          (k.read_mono (by xtrop only [q.good i]) ((T b).antitone h)) (shift p v lt)
    · rw [Sub.bot_leak]; rtrop
  rw [Sub.delta,a,zero_add]
  unfold close
  xrtrop +zetaDelta only [bnd,Sub.join_leak (K b p) (N b p)]

end

abbrev Cards := ∀ i, q.Card i
abbrev Stores := ∀ i, q.Store i

/-- Sweep inputs: a set of target flags and matching optimal mask flags. -/
structure Sheet where
  T : q.Cards
  M : q.Stores
  target (i) : (T i).On (q.face i).grid
  stored (i) : (M i).On (q.face i).grid
  optimal (i t) : q.best i ((T i).cut t) ((M i).cut t)

@[implicit_reducible] def sheetLaw :=
  Law.pull (fun x : q.Sheet => (x.T,x.M))

attribute [instance] sheetLaw

instance : AllLegal q.Sheet := ⟨fun x => legal_all (x.T,x.M)⟩

@[legal] theorem legal_T : Legal (Sheet.T (q := q)) := by
  legal_intro P x hx
  change Plot (fun p => ((x p).T,(x p).M)) at hx
  exact hx.1

@[legal] theorem legal_M : Legal (Sheet.M (q := q)) := by
  legal_intro P x hx
  change Plot (fun p => ((x p).T,(x p).M)) at hx
  exact hx.2

@[legal] theorem legal_sheet : Legal (Sheet.mk (q := q)) := by
  legal_intro P _x hx _y hy _a _ha _b _hb _c _hc
  exact ⟨hx,hy⟩

theorem sheets (T : B → q.Cards)
    (grid : ∀ b i, (T b i).On (q.face i).grid)
    (l : Legal T := by legal) :
    ∃ x : B → q.Sheet, Legal x ∧ ∀ b, (x b).T = T b := by
  choose M h m e using fun i => q.stores i (fun b => T b i)
    (fun b => grid b i) (by legal)
  have : Legal M := Deck.legal_pi h
  exact ⟨fun b =>
    ⟨T b,fun i => M i b,grid b,fun i => m i b,fun i => e i b⟩,by legal,fun _ => rfl⟩

namespace Sheet

variable {q} (x : q.Sheet)

/-- The paid condition required for receipts (not for playing). -/
def Paid := ∀ i, k.PaidFlag (q.s i) (x.T i)

def gate (i) (t : ℝˢ) : q.game.b.Gate i := ((x.T i).cut t,(x.M i).cut t)

@[legal] theorem legal_gate : Legal (gate (q := q)) := by unfold gate; legal

theorem under (i) {t} (h : t ≤ -q.wall i) : x.gate i t = ⊤ :=
  Prod.ext (((q.face i).box (x.target i)).low h) (((q.face i).box (x.stored i)).low h)

theorem over (i) {t} (h : q.wall i < t) : x.gate i t = ⊥ :=
  Prod.ext (((q.face i).box (x.target i)).high h) (((q.face i).box (x.stored i)).high h)

theorem mono (i) : Antitone (x.gate i) := fun _ _ h =>
  ⟨(x.T i).antitone h,(x.M i).antitone h⟩

theorem aligned (i) {t u} (h : Together q.η t u) :
    x.gate i t = x.gate i u :=
  Prod.ext ((q.face i).equal (x.target i) h) ((q.face i).equal (x.stored i) h)

theorem sound (p : x.Paid) (i t) :
    Sound (q.good_f i) (x.gate i t).1 (x.gate i t).2 :=
  ⟨(p i).cut t,x.optimal i t⟩

/-- Stage profile. -/
def play (t : ℝˢ) : q.game.Profile where
  gate i u := x.gate i (t - q.o i u)
  ok := by legal
  best i _ := x.optimal i _

def high (t : ℝˢ) : q.game.b.State := fun i => x.gate i (t-q.radius i)

def low (t : ℝˢ) : q.game.b.State := fun i => x.gate i (t+q.radius i)

@[legal] theorem legal_play : Legal (play (q := q)) := by unfold play; legal
@[legal] theorem legal_high : Legal (high (q := q)) := by unfold high; legal
@[legal] theorem legal_low : Legal (low (q := q)) := by unfold low; legal

theorem play_anti : Antitone x.play := fun _ _ h i _ => x.mono i (sub_le_sub_right h _)

theorem tune (p : x.Paid) (t) : q.game.Tune (x.play t) :=
  fun i _ => (p i).cut _

theorem slide (p : x.Paid) (t) :
    q.speeds.Slide q.ε (x.play t) (x.play (t+q.dt)) (x.high t) (x.low t) where
  pos := q.ε_ok.1
  small := by xrtrop only [q.ε_ok]
  down := x.play_anti (by xtrop only [q.dt_ok])
  tune := x.tune p _
  tune' := x.tune p _
  hi i := x.sound p i _
  lo i := x.sound p i _
  le i := x.mono i (by xtrop only [q.radius_ok i])
  shift i F _ := q.mean_shift i t (fun u => F (x.gate i u))

theorem start (i u) : (x.play (-q.A+q.dt)).gate i u = ⊤ :=
  x.under i (by xtrop only [q.dt_ok,q.cover i,q.o_bounds i u])

theorem top {t} (h : t ≤ -q.stop) : q.game.Win (x.play t) (q.tilt t) ⊤ :=
  q.forced_top h _ (fun i _ => x.under i)

theorem bot {t} (h : q.stop < t) : q.game.Win (x.play t) (q.tilt t) ⊥ :=
  q.forced_bot h _ (fun i _ => x.over i)

end Sheet

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
