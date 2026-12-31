module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Slope
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.WinchLaw.Winch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.Ringing.LoopWalk
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBase

/-!
# Pull both speeds on walks

For horizontal actions use Winch on a single entry;
we need this also for both sides of a tile.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open DG Emission Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair Illum _root_.CategoryTheory Travel
set_option autoImplicit false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {c : Seal.Mode} {A : f.S.Request}
    {F G J : Face} {i j : (f.S.theme I).Pad U}
    {m n o : f.records I} {s : ℕ → ℕ}
    [WinchLaw] [DayLaw]
local notation "Y" => f.years I
local notation "D" => bareDepot f.K c

lemma Slalom.gate {p} (h : (D).Gate U Y p s F G m) :
    Slalom f U c F G m m ((D).enter U Y F G m) :=
  fun _ _ _ _ u v ↦ WinchLaw.slide h.src.choose_spec h.tgt.choose_spec h.admission
    u.toCamera v.toCamera

lemma Slalom.incl {p r} (h : (Y).Incl U p s F m n r) :
    Slalom f U c F F m n ((D).incl U Y F m n) :=
  fun _ _ _ _ u v ↦ WinchLaw.slide h.src.choose_spec h.tgt.choose_spec (h.admission c)
    u.toCamera v.toCamera

variable [CoreLaw]

lemma Slalom.step {p e} (h : (D).Step U Y p s F m n o e) :
    Slalom f U c F F m n e := by
  have := h.iso
  have : e = (D).incl U Y F m o ≫ CategoryTheory.inv ((D).incl U Y F n o) := by
    rw [← h.eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  exact (incl h.left).comp ((incl h.right).inv (iso := h.iso)) h.left.tgt

variable [Theme.GrowLaw] [BareLaw]
open Loop

lemma Slalom.walk {p} (h : Ringing U f.y p s A F J)
    (hi : Loop.Fits A F J i) (hj : Loop.Fits A F J j) (ht : i.tempo ≤ j.tempo) :
    Slalom f U c F F i.data j.data ((D).walk Y (patch A I) F J i j) := by
  have l := (bareLaw f.K c).toBasicLaw
  have tr := h.once.tracks l
  refine (Tram.Road.rec (motive := fun i j e _ =>
    Loop.Fits A F J i ∧ Loop.Fits A F J j ∧ Slalom f U c F F i.data j.data e)
    (edge := ?_) (refl := ?_)
    (symm := fun {_ _ _} iso _ _ k ↦ ⟨k.2.1, k.1, k.2.2.inv (iso := iso)⟩)
    (trans := fun _ _ g k ↦ ⟨g.1, k.2.1, g.2.2.comp k.2.2 (h.once.grown k.1)⟩)
    (tr.road hi hj ht)).2.2
  · intro _ _ _ t
    refine ⟨t.src, t.tgt, ?_⟩
    rw [← tr.edge t]
    exact step (h.once.step l t)
  · intro _ fit
    refine ⟨fit, fit, ?_⟩
    have g := h.once.grown fit
    rw [← l.base.enter_id g]
    exact gate (g.gate D)

lemma Down.walk [BookLaw] [Price.InitialAPI] {p} (h : Ringing U f.y p s A F J)
    (hi : Loop.Fits A F J i) (hj : Loop.Fits A F J j) (ht : i.tempo ≤ j.tempo) :
    Down f c A J F F i j ((D).walk Y (patch A I) F J i j) := by
  have l := bareLaw f.K c
  refine ⟨⟨_, _, h⟩, hi, ?_, Slalom.walk h hi hj ht, h.walk l hi hj ht⟩
  exact Fall.flat (h.once.passport l.toBasicLaw hi hj ht)
    ((h.once.grown hi).choose_spec.lights c).staffed
    ((h.once.grown hj).choose_spec.lights c).staffed

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
