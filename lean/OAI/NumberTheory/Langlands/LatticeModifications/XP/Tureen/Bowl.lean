module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen.Stir

/-!
# Serving both stations on a shared pencil
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen

open Supply PIT Emission

open Oriel EyeYear _root_.CategoryTheory DG Probe Lab

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I}
  {F G : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t u : Narrow x} {σ : Type}
  [Serre.Available.{0}]

local notation "B" => t.bill U F a m
local notation "C" => u.bill U G a m
variable (j : (x.stage U).Includes F m G m)
  (sub : F ⊆ G) (slots : F.slots = G.slots)

local notation "J" => into j t u a

include sub slots

omit [Serre.Available] in
private lemma scaled {c : Stamp (x.machine m)} (h : c.Scaled (m.station U F) 1) :
    c.Scaled (m.station U G) 1 where
  allowed := ⟨h.allowed.valid, h.allowed.fits.mono fun _ f => f.enlarge sub⟩
  mark := h.mark.mono fun _ ⟨⟨e,w,f⟩,g⟩ =>
    ⟨⟨e.trans slots, w, f.enlarge sub⟩, fun ne =>
      g (Finset.image_nonempty.mp (show F.slots.Nonempty from
        slots.symm ▸ (Face.slots_nonempty (F := G) ne)))⟩
  spare := h.spare
  scale_bound := h.scale_bound
  tends := h.tends

private lemma placed {P : Type} [SmallCategory P] {A : Abacus (x.machine m) ℚ P}
    (h : A.Placed B 1 (.id _)) : A.Placed C 1 J where
  pos := h.pos
  scaled := scaled sub slots h.scaled
  packet := h.packet
  seed := h.seed

variable [Fintype σ] {f : σ → Fee} {p : Route (Option F) (Option G)}

omit sub slots [Serre.Available] in
lemma path
    (map : ∀ w y, p (duo w y) = duo (F.route G w) y)
    (h : ∀ i, (f i).Live F a)
    (w) : (Fee.stencil G f).route w = p ((Fee.stencil F f).route w) := by
  have P (x) : p x = p.lin x := by
    have zero : p 0 = 0 := by simpa using map 0 0
    simpa only [zero, zero_add] using p.move 0 x
  have lin : cx (rx (Fee.stencil G f).mat) =
      p.lin.comp (cx (rx (Fee.stencil F f).mat)) := by
    refine Euler.linearMap_ext fun i => ?_
    rw [LinearMap.comp_apply, ← P, ← rc_axis, cx_rc, cx_rc, rx_axis, rx_axis,
      Stencil.mat_axis, Stencil.mat_axis]
    dsimp only [Fee.stencil, Fee.label]
    rw [qr_duo, qr_duo, rc_duo, rc_duo, map, Face.route_apply, Face.extendTo_rc,
      Face.extendTo_qr, (h i).white.supports.extendTo_pack]
  rw [P, Stencil.route_apply, Stencil.route_apply, lin]
  simp [Fee.stencil]

theorem serve [Service] [Forge.DialLaw]
    (ht : t.Backed U F a m b s)
    (mid : u.Backed U F a m b s)
    (hu : u.Backed U G a m b s)
    (echo : DishEcho t u U F a m)
    (live : ∀ i, (f i).Live F a) :
    ∃ (d : σ → ℕ) (A : Abacus (x.machine m) ℚ (Line ℚ d)),
      A.Valid B (Fee.stencil F f) 1 (.id _) ∧ A.Valid C (Fee.stencil G f) 1 J := by
  obtain ⟨z, left, right⟩ := wheel ht mid echo hu sub slots live
  exact ⟨_,_, left.valid ht, placed j sub slots (left.valid ht).toPlaced, right.calibrated hu⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen
