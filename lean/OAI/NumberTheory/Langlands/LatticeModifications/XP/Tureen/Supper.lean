module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen.Bowl
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink

/-! # Passage from paid narrow to paid rich scene -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen

open Supply PIT Emission
open Oriel EyeYear _root_.CategoryTheory DG Probe Lab

variable [Service] [Forge.DialLaw] [Atlas] [MonocleAPI] [SwitchgearAPI]
section
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I}
  {F G : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t u : Narrow x}
  [Serre.Available.{0}]

local notation "B" => t.bill U F a m
local notation "C" => u.bill U G a m
variable (j : (x.stage U).Includes F m G m)
  (sub : F ⊆ G) (slots : F.slots = G.slots)

local notation "J" => into j t u a
include sub slots

private theorem supper {p : Route (Option F) (Option G)}
    (ht : t.Backed U F a m b s)
    (mid : u.Backed U F a m b s)
    (hu : u.Backed U G a m b s)
    (echo : DishEcho t u U F a m)
    (map : ∀ w y, p (duo w y) = duo (F.route G w) y) :
    Nonempty (TillLink B C J (wedge F a).cone p 1) := by
  have n := ht.choose_spec.age.nonempty
  have lit := ht.choose_spec.lit
  have live := fan_live lit.unary lit.pos
  obtain ⟨d,A,L,R⟩ := serve j sub slots ht mid hu echo live
  obtain ⟨v⟩ := MonocleAPI.get ht
  obtain ⟨w⟩ := MonocleAPI.get hu
  have link := replay j sub slots ht hu echo L R v w
  exact ⟨{
    σ := _
    d := d
    s := _
    t := _
    route := path map live
    covers := fan_covers n lit.pos
    a := A
    b := A
    x := 1
    y := 1
    src := L
    tgt := R
    high := L.high ht.life.polished.toStocked (fan_enters n lit.pos)
    faired := ⟨(bare x U F m).reader.heart, v.see, w.see, 1, 1,
      v.scales, w.scales, one_pos, one_pos, link, by simp⟩
  }⟩

end

theorem dish_of [CanvasLaw] [CastLaw] [Test.RFLaw] : DishLaw := by
  constructor
  intro _ I K _ T x t u U F G a m b s z p sub slots j ht mid hu echo map ad
  obtain ⟨k⟩ := supper j sub slots ht mid hu echo map
  have h := k.points ht.life.polished hu.life.polished z z ad le_rfl
  refine ⟨_, h.toPassport, ?_⟩
  obtain ⟨i⟩ := h.gen
  change Nonempty (_ ≅ ((u.scene U G a m).gen z).pre
    ((j.seeds _).comp (u.entrance U G a m)))
  rw [← enter (t := t) j]
  exact ⟨(Graph.Rep.preF (t.entrance U F a m)).mapIso i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen
