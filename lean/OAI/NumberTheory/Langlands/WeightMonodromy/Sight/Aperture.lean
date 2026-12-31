module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Slate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Conductor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Shot.Flash
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Travel
public import OAI.NumberTheory.Langlands.EN.LiftGeo.Tight

/-!
# Kites through thickness

An aperture through a shot implies transfer tickets for all requested
active marker kites eventually in tile scale. It will also allow for
passive tickets independently.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic Filter EN Thick

variable {p : ℕ} [Fact p.Prime] {d : Drift p} {q : d.Trial}
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {F : SGFun kit.groupoid (Row.core C)}
  {G : Geo kit} {gs : ℕ → Geo finiteKit}

/-- Limit-lift conductor capable of moving all raw-good families. -/
def Aperture (s : Shot q) (L : GeoLimit gs G) (b : LiftGeo G S F)
    (adm : ∀ i, Jets.Admissibility p (gs i)) (c : Conductor s.toSplit S) : Prop :=
  ∀ {A} (y : q.Ω → State G A)
    (z : ∀ i, q.Ω → State (gs i) (family.lens.seq A i)),
    (∀ t, L.Rep (fun i => z i t) (y t)) →
    (∀ t, b.Tight (y t)) →
    y (.inr (.inr q.c)) = 0 →
    (∀ᶠ i in U.f, s.Captured (z i) ∧ ∀ j, adm i d q j → j.good (z i)) →
    c.Has (fun i => b.map (y (.inr (.inl (s.x i))))) (b.map (y (.inl ())))

variable [LMS.CenterAPI.{0}] [Rack.DeleteAPI.{0,0}]
variable {L : GeoLimit gs G} {b : LiftGeo G S F} {adm : ∀ i, Jets.Admissibility p (gs i)}
variable {K : GField} {a : Nat.Primes} {ρ : Gp p → K.G}

theorem Aperture.airborne {s : Shot q} {c : Conductor s.toSplit S}
    (h : Aperture s L b adm c) {A} (y : q.Ω → State G A) (hy : ∀ t, b.Tight (y t))
    (h0 : y (.inr (.inr q.c)) = 0) (hs : s.Has (ρ ∘ q.gt))
    (w : Jets.Projection.Airborne L adm ρ q y) :
    c.Has (fun i => b.map (y (.inr (.inl (s.x i))))) (b.map (y (.inl ()))) := by
  have hh := h (fun t => (0 : State G w.pad.label.lab) ⊗ₑ y t) w.z w.rep
    (fun t => (b.tight_tens ..).mpr ⟨b.tight_zero, hy t⟩)
    (by rw [h0, zero_tens_zero])
    (w.good.mono fun i hi => ⟨s.captured 0 (hs.mono (w.captured i)) (w.outer i), hi⟩)
  simp only [b.map_tens, b.map_zero] at hh
  exact Conductor.delete_left (Conductor.of_act (F.mulIso _ _) hh)

/-- Ticket for every requested marker at this tile width. -/
def Strings {Key : Drift p → Type*} (r : Slate K.G Key)
    (ρ : Gp p → K.G) (k : Jets.Projection G K a) (b : LiftGeo G S F)
    {s : Shot r.q} (c : Conductor s.toSplit S) (D : ℝ) : Prop :=
  ∀ m ∈ r.ms, c.Has
    (fun i => b.map (k.kite D (r.src ρ s m i) (r.N*r.w)).state)
    (b.map (k.kite D (r.tgt ρ m) (r.N*r.v)).state)

theorem Aperture.strings {Key : Drift p → Type*} {r : Slate K.G Key}
    {s : Shot r.q} {c : Conductor s.toSplit S} (h : Aperture s L b adm c)
    {k : Jets.Projection G K a} (hk : k.Travels L adm ρ) (hs : r.captured ρ s) :
    ∀ᶠ D in atTop, Strings r ρ k b (s := s) c D := by
  unfold Strings
  rw [eventually_all_finset]
  intro m hm
  filter_upwards [hk r.d r.q r.clear r.w r.v r.N r.w.property r.v.property
    r.height_pos r.ratio m (r.mobile m hm)] with D hD
  refine h.airborne _ ?_ rfl hs hD.some
  rintro (_|(_|_))
  · exact b.tight_of_capped _ (k.kite ..).capped
  · exact b.tight_of_capped _ (k.kite ..).capped
  · exact b.tight_zero

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
