module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentRigidity
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentTail
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LimitComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Pairing

/-!
# Cold metric; transfer through paired prices

Every snowy model gives full apartment geometry, and a comparison
on lit (rational good format) tracks for every warmer furnace
paired with it, hence geometry including component membership,
contraction of distances, agreement of calls if distance doesn't
shrink. Thus the full warm apartment metric (and call equality on
all apartments) once the warm positive-sheet metric is known.

Uses Conjecture.Template etc.; see imports.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit
open Tensor.Flat

variable {ι : Type} {m : ValuedScale ι} {v : ι → Profile} {n : ℕ}

namespace ColdModel.RealizesProfiles

variable [ColdSwitchLaws] {b : ColdModel m} (h : b.RealizesProfiles v)
include h

lemma icy : b.screen.RigidApartment where
  armed := ValuationType.armed_arch
  frame {_ _ _} hx {d p _} e := by
    obtain ⟨z,rfl⟩ := e
    rw [Screen.InFrame,show b.screen.display z.track = _ from h.eq_pick z]
    exact h.frame _ hx.hasRate _
  agree {X _ _} hx {d p _} e q eq := by
    obtain ⟨z,rfl⟩ := e
    apply b.screen.view_eq
    rw [show b.screen.display z.track = _ from h.eq_pick z]
    have k := h.skid d hx.hasRate (.fixed q) p
    have : energy X.rate (p.lim - (Course.fixed (m := m) q).lim) = 0 := by
      rcases eq with e|e
      · simp [e,energy]
      · simp [e]
    rw [this] at k
    exact k.zero (by rw [vol_onDeck, vol_onDeck])
  straight hx d x y t :=
    (h.interpolate d (.fixed x) (.fixed y) (h.frame d hx.hasRate _)
      (h.frame d hx.hasRate _) (.fixed t)).2
  wire hx a u := by
    let x := Drop.fixed (m := m) a
    let y := Drop.fixed (m := m) u
    exact (congrArg (· ^ 2)
      ((h.sharp_wire hx.hasRate x).dist (h.sharp_wire hx.hasRate y)).symm).trans
        (h.cell_d_wire hx.hasRate x y)

lemma shiny : b.screen.Shiny := h.icy.shiny

end ColdModel.RealizesProfiles

section

-- The local rigidity fact about calls follows immediately from
-- ShiftedLattice.Metric: in the squared distance for a shifted pair, both
-- squared tails can only go down, but the total is unchanged.
variable {X Y : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
  [Lattice Y] [Book Y] [MetricSpace Y] [Priced Y]
  {x x' : X} {y y' : Y}

private lemma tail_sq_le (c : call x x' ≤ call y y') (s : ℝ) :
    tail x x' s ^ 2 ≤ tail y y' s ^ 2 := by
  rw [tail_sq,tail_sq]
  exact mul_le_mul_of_nonneg_left
    (MeasureTheory.integral_mono (integrable_call_Ioi ..) (integrable_call_Ioi ..) c)
    (by norm_num)

lemma call_rigid (c : call x x' ≤ call y y') (c' : call x' x ≤ call y' y)
    (e : vol x = vol y) (e' : vol x' = vol y')
    (d : dist x x' = dist y y') :
    call x x' = call y y' := by
  have h : (fun s => tail x x' s ^ 2) = (fun s => tail y y' s ^ 2) := by
    funext s
    have a : dist (shift x s) x' ^ 2 = dist (shift y s) y' ^ 2 := by
      rw [dist_shift_sq,dist_shift_sq,e,e',d]
    simp only [dist_sq_tail,tail_shift_left,tail_shift_right,zero_add] at a
    linarith only [a, tail_sq_le c s, tail_sq_le c' (0-s)]
  funext s
  have dx := tail_sq_hasDerivAt x x' s
  rw [h] at dx
  linarith only [dx.unique (tail_sq_hasDerivAt y y' s)]

end

structure ColdFrame [Hot] (b : ColdModel m) {X : Safe m} (x : Track X) : Prop where
  lit : x.NormalizedTrack
  frame : b.screen.InFrame x

variable [ColdSwitchLaws]

namespace ColdModel.RealizesProfiles
variable {X Y : Safe m} {b : ColdModel m} (h : b.RealizesProfiles v)
include h

lemma frost (hx : X.Warm) {d : Deck X Y n} {p x} (e : d.Played p x) :
    ColdFrame b x :=
  ⟨by obtain ⟨z,rfl⟩ := e; exact z.lit hx.allows, h.icy.frame hx e⟩

end ColdModel.RealizesProfiles

open OAI.Analysis Screen VaryingThermalComparison

lemma Screen.InFrame.vol_view {s : Screen m} {X : Safe m} {x : Track X}
    (h : s.InFrame x) (k : x.NormalizedTrack) : vol (s.view x) = 0 := by
  rw [← liftH_inj (H := OAI.Analysis.RealGerm s.C.U), (Component.liftH_vol (s.view x)), map_zero, h.val]
  exact k.vol_showOn s

namespace PairingV

variable {C : PriceSystem ι} {b : ColdModel C.mood}

omit [ColdSwitchLaws] in
@[implicit_reducible]
def thermalComparison (h : PairingV C b v) : VaryingThermalComparison C where
  v := v
  tight := h.tight
  R := fun _ => ⊥
  σ := fun _ => .id _
  lands := fun _ z => (bot_le : ⊥ ≤ C.K) z
  skirt := h.skirt
  b := b
  τ := fun _ => .id _
  melts := h.melts
  side := h.side

variable [Slate] (h : PairingV C b v) {X : Safe C.mood} {x y : Track X}
include h

lemma dominates (k : x.NormalizedTrack) (l : y.NormalizedTrack) (s r : ℝ) :
    call (b.screen.display x) (b.screen.display y) s ≤ liftH r →
    call (x.lat C) (y.lat C) s ≤ liftH r := by
  have e := (Sail.ofLit h.thermalComparison k).dominate (Sail.ofLit h.thermalComparison l) s r
  rwa [Sail.ofLit_cold,Sail.ofLit_cold,Sail.ofLit_warm,Sail.ofLit_warm] at e

lemma live_frame (k : ColdFrame b x) : (live C).InFrame x := by
  have e := (Sail.ofLit h.thermalComparison k.lit).frame
  rw [Sail.ofLit_cold, Sail.ofLit_warm] at e
  exact e k.frame

lemma call_le (k : ColdFrame b x) (l : ColdFrame b y) :
    call ((live C).view x) ((live C).view y) ≤
      call (b.screen.view x) (b.screen.view y) := by
  intro s
  apply (HeightGroup.strictMono_liftH (H := OAI.Analysis.RealGerm (live C).C.U)).le_iff_le.mp
  rw [(h.live_frame k).call (h.live_frame l)]
  exact h.dominates k.lit l.lit _ _ (k.frame.call l.frame s).ge

lemma dist_le (k : ColdFrame b x) (l : ColdFrame b y) :
    dist ((live C).view x) ((live C).view y) ≤ dist (b.screen.view x) (b.screen.view y) :=
  GHZ.dist_le_of_call (h.call_le k l) (h.call_le l k)

lemma dist_iff (k : ColdFrame b x) (l : ColdFrame b y) :
    dist ((live C).view x) ((live C).view y) = dist (b.screen.view x) (b.screen.view y) ↔
     (call ((live C).view x) ((live C).view y) = call (b.screen.view x) (b.screen.view y) ∧
      call ((live C).view y) ((live C).view x) = call (b.screen.view y) (b.screen.view x)) :=
  have e := ((h.live_frame k).vol_view k.lit).trans (k.frame.vol_view k.lit).symm
  have e' := ((h.live_frame l).vol_view l.lit).trans (l.frame.vol_view l.lit).symm
  ⟨fun d => ⟨call_rigid (h.call_le k l) (h.call_le l k) e e' d,
    call_rigid (h.call_le l k) (h.call_le k l) e' e (by rw [dist_comm,d,dist_comm])⟩,
   fun ⟨a,c⟩ => GHZ.dist_eq_of_call a c⟩

lemma light : (live C).Light where
  armed := h.armed
  frame {_ _ _} hx {_ _ _} e := h.live_frame (h.toRealizesProfiles.frost hx e)
  agree {_ _ _} hx {d _ _} e q eq := by
    apply dist_le_zero.mp
    exact (h.dist_le (h.toRealizesProfiles.frost hx e) (h.toRealizesProfiles.frost hx (d.played _))).trans_eq
      (dist_eq_zero.mpr (h.toRealizesProfiles.icy.agree hx e _ eq))
  cheap hx d _ _ _ _ :=
    (pow_le_pow_left₀ dist_nonneg (h.dist_le (h.toRealizesProfiles.frost hx (d.played _))
      (h.toRealizesProfiles.frost hx (d.played _))) _).trans_eq (h.toRealizesProfiles.shiny.iso hx d ..)

end PairingV
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
