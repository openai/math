module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Trial.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Coin

/-!
# Ramps for pole sampling

Block stands serving joint bills.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign Trial

structure Ramp (a : Trial w) where
  layout (b : w.B) : Layout ((w.key b).scope l) (w.word b).shape (w.badges b).slots
  active (b) : (layout b).Active (a.r b).v0.tariff a.U (a.r b).v
  d : ℝ
  gap (b) : (layout b).gap ≤ d

namespace Piece

abbrev Claim (w : Piece l) (s : w.Face) :=
  Bill (w.sheet s).Strings w.setting.D (Poster l w.Slot)

/-- Block poster with the same claim label attached. -/
def claim {s : w.Face} (c : w.Claim s) (b : w.B) :
    Bill (w.page s b).Strings w.setting.D (Poster ((w.key b).scope l) (w.Slots b)) where
  foot j := c.foot ⟨b, j⟩
  sel := c.sel
  x := w.restrict s b c.x

end Piece

namespace Ramp

lemma nonempty [HaveLayout] (a : Trial w) : Nonempty (Ramp a) := by
  choose L active using fun b => activeLayout (a.valid_r b)
  obtain ⟨d, hd⟩ := (eventually_all.mpr fun b => eventually_ge_atTop (L b).gap).exists
  exact ⟨⟨L, active, d, hd⟩⟩

variable {s : w.Face} {a : Trial w} (M : Ramp a) (c : w.Claim s)

lemma ready : ∀ᶠ i in a.U.f, ∀ b, (M.layout b).Ready ((a.r b).v i) :=
  eventually_all.mpr fun b => (M.active b).ready

abbrev stand (b : w.B) :=
  (a.watch s b).stand (w.views s b) (M.layout b) (Piece.claim c b)

abbrev batch (R : ℝ) (b : w.B) :=
  (M.stand c b).jobs (a.r b) (w.badges b) (fun _ => 1) (R • 1)

def zone (R : ℝ) : Set a.Point :=
  {x | ∀ b, ⟨x.1, x.2 b⟩ ∈ M.batch c R b}

lemma zone_mem {R : ℝ} {i} {x : a.Pose i} :
    ⟨i, x⟩ ∈ M.zone c R ↔
      ∀ b, (x b).Inside (a.r b).x ((a.r b).micro i) (w.badges b) ∧
          x b ∈ (M.stand c b).zone i (fun _ => R) := by
  refine forall_congr' fun b => ?_
  have e : (1:ℝ) • R • (1 : ((w.key b).setup S).Pegboard (w.badges b).slots → ℝ) =
      (fun _ => R) := by ext; simp
  rw [← e]; rfl

lemma area : ∏ b, (M.stand c b).area = c.foot.area := by
  trans ∏ b, (Piece.claim c b).foot.area
  · exact Finset.prod_congr rfl fun b _ => Layout.area_stand ..
  · exact (Fintype.prod_sigma fun j : w.Slot => (c.foot j).area).symm

lemma good (b) : (M.stand c b).Good a.U (a.r b).v0.tariff :=
  (a.watch s b).good (w.views s b) (M.active b) _

lemma staffed (b) : (M.stand c b).Staffed (a.r b) (w.badges b) a.U :=
  (a.watch s b).staffed (w.views s b) (M.active b) (a.valid_r b) rfl _

lemma wing (b) : 1 ∈ Crystal.wing (M.stand c b).cone := (M.active b).wing

lemma through (a : Trial w) (c : w.Claim s) (D : ℝ) :
    ∀ᶠ i in a.U.f, ∀ x : a.Pose i,
      CrossNear (.const D) c.x (a.strings s x) ↔
      ∀ b, Through D ((a.watch s b).launch (Piece.claim c b).x i)
        ((a.watch s b).strings (w.views s b) i (x b)) := by
  filter_upwards [eventually_all.mpr fun b => (a.watch s b).launch_through
    (w.views s b) (a.valid_r b).v (w.sees s b) D] with i ht x
  constructor
  · exact fun h b => (ht b _ _).mp (w.restrict_cross s h b)
  · intro h
    have g b := (ht b _ _).mpr (h b)
    exact ⟨fun j => (g j.1).lat j.2, fun j => (g j.1).aux j.2⟩

lemma of_zone (R : ℝ) (hR : 0 < R) :
    ∀ᶠ i in a.U.f, ∀ x : a.Pose i, ⟨i, x⟩ ∈ M.zone c R →
      CrossNear (.const R) c.x (a.strings s x) ∧ c.foot.Trace (a.label x) := by
  filter_upwards [M.ready, through a c R] with i hr ht x hx
  replace hx := (M.zone_mem c).mp hx
  have h b := (hr b).of_zone hR (hx b).2
  exact ⟨(ht x).mpr (fun b => (h b).1), fun j => (h j.1).2 j.2⟩

def Inside (a : Trial w) {i} (x : a.Pose i) :=
  ∀ b, (x b).Inside (a.r b).x ((a.r b).micro i) (w.badges b)

lemma to_zone (R : ℝ) (hR : 0 < R) :
    ∀ᶠ i in a.U.f, ∀ x : a.Pose i, Inside a x →
      CrossNear (.const (R + M.d)) c.x (a.strings s x) →
      c.foot.Trace (a.label x) → ⟨i, x⟩ ∈ M.zone c R := by
  filter_upwards [M.ready, through a c (R + M.d)] with i hr ht x ins near loc
  refine (M.zone_mem c).mpr fun b => ⟨ins b, (hr b).to_zone _ _ _ _ hR _ ?_
    (fun j => loc ⟨b, j⟩)⟩
  have g := (ht x).mp near b
  exact ((Scene.Near.crossNear g).mono
    (Shape.Depths.const_mono (add_le_add le_rfl (M.gap b)))).near

def wharf {A : Type*} [Preorder A] (s : w.Face) (P : Surface a.Sky A) :
    Wharf P (w.sheet s).Strings w.setting.D (Poster l w.Slot) where
  registry := a.roll home s
  pole c R := a.U.sees (M.zone c R)

end Ramp
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
