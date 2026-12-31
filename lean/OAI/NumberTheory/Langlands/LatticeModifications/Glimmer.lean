module

public import OAI.NumberTheory.Langlands.LatticeModifications.Helix
public import OAI.NumberTheory.Langlands.LatticeModifications.Jog
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Swing

/-! Palette inclusion and turns of the dial. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall


open Supply Euler _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {f g : Face}

theorem rxExtend_nonneg {x} (hx : 0 ≤ x) : 0 ≤ rx (f.extendTo g) x := by
  rw [Face.rx_extendTo]; exact Face.extendTo_nonneg hx

theorem rxExtend_lit (h : f ⊆ g) {x} (hx : x ≠ 0) : rx (f.extendTo g) x ≠ 0 := by
  rw [Face.rx_extendTo]
  intro e
  apply hx
  apply_fun g.extend at e
  rw [Face.extend_extendTo h, map_zero] at e
  exact f.pack_extend x ▸ e ▸ map_zero _

theorem rxExtend_axis (h : f ⊆ g) (i : f) :
    rx (f.extendTo g) (axis i) = axis ⟨i, h i.2⟩ := by
  funext j
  rw [Face.rx_extendTo, Face.extendTo_apply, Face.extend_apply, axis_eq_single,
    axis_eq_single, Pi.single_apply]
  split
  · rw [Pi.single_apply]
    simp only [Subtype.ext_iff]
  · rename_i hj
    have ne : j ≠ ⟨i, h i.2⟩ := by intro e; subst j; exact hj i.2
    simp [ne]

theorem rxExtend_ext {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : f ⊆ g) (a : (f → ℝ) →ₗ[ℝ] E) (b : (g → ℝ) →ₗ[ℝ] E)
    (e : ∀ i : f, b (axis ⟨i, h i.2⟩) = a (axis i))
    (x) : b (rx (f.extendTo g) x) = a x := by
  have : b.comp (rx (f.extendTo g)) = a :=
    linearMap_ext fun i => by rw [LinearMap.comp_apply, rxExtend_axis h]; exact e i
  exact LinearMap.congr_fun this x

theorem paint_one {L : Type} {c : ClockData L} (s : Schedule c) (i : f) :
    s.paint f (axis i) = c.ink (s.side i) (s.color i) := by
  simp [Schedule.paint, ClockData.tint_apply, axis_eq_single, Pi.single_apply]

theorem ink_equal {L : Type} {c : ClockData L} (s t : Schedule c)
    (h : f ⊆ g)
    (e : ∀ i ∈ f, s.side i = t.side i ∧ s.color i = t.color i)
    (x) : t.paint g (rx (f.extendTo g) x) = s.paint f x := by
  apply rxExtend_ext h
  intro i
  rw [paint_one, paint_one, (e i i.2).1, (e i i.2).2]

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace FieldSetup

lemma Jog.shift_len {z : S.Leg} {a b : S.clock.Color} (h : shift p z a b) (j) :
    S.clock.len b j = S.clock.len a j /
      if j.fst = .inl z then (p : ℝ) else 1 := by
  unfold ClockData.len
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.property.pos
  rw [h, Real.exp_sub]
  split <;> [rw [Real.exp_log hp]; rw [Real.exp_zero]]

lemma Jog.shift_span {z : S.Leg} {a b : S.clock.Color} (h : shift p z a b) (j) :
    S.clock.span (S.clock.len b) j = S.clock.span (S.clock.len a) j /
      if j = .inl z then (p : ℝ) else 1 := by
  rcases j with j | j
  · rw [ClockData.span_inl, ClockData.span_inl, shift_len h, shift_len h, add_div]; rfl
  · rw [ClockData.span_inr, ClockData.span_inr, shift_len h, shift_len h, sub_div]

namespace Scope.Quake

variable {l : S.Scope p} {q q' : l.Quake}
  (s t : Schedule S.clock) (h : q.SoundWave) (h' : q'.SoundWave)

theorem dial_axis (i : f) (j) :
    (q.dial h f (s.paint f)).width (axis i) j =
      S.clock.span (S.clock.len (s.color i)) (q.ray h j) := by
  rw [dial_width, paint_one, ClockData.bleed_ink]

theorem includes (fg : f ⊆ g) (e : ∀ i ∈ f, s.color i = t.color i) :
    (q.dial h f (s.paint f)).Includes (q.dial h g (t.paint g)) (f.extendTo g) := by
  refine ⟨fun a => rxExtend_nonneg a, fun _ => rxExtend_lit fg, rxExtend_ext fg _ _ ?_⟩
  intro i
  funext j
  rw [dial_axis, dial_axis, e i i.2]

theorem Rotate.width {z} (r : Rotate z q false q' false) (fg : f ⊆ g)
    (e : ∀ i ∈ f, Jog.shift p z (s.color i) (t.color i))
    (x) :
    (q.dial h g (s.paint g)).width (rx (f.extendTo g) x) =
      (r.rotor h).symm.width ((q'.dial h' f (t.paint f)).width x) := by
  rw [← (r.rotor h).width_left ((q.dial ..).width _)]
  apply congrArg
  refine rxExtend_ext fg _ ((r.rotor h).width.comp _) ?_ x
  intro i
  funext j
  obtain ⟨k,rfl⟩ := (r.rotor h).panel.surjective j
  rw [LinearMap.comp_apply, Shape.Rotor.width_panel, dial_axis]
  erw [dial_axis t h', r.ray h h', Jog.shift_span (e i i.2)]
  rcases r.laps h k with ⟨w,d⟩ | ⟨w,d⟩
  · rw [d, zpow_one, ite_eq_left w]
  · rw [d, zpow_zero, ite_eq_right w]

end Scope.Quake
end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
