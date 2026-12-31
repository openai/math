module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Tap
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Dancer
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Bounce
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Aperture

/-!
# Dancers: cash estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal MeasureTheory Set
open scoped Pointwise Topology


namespace Dancer

variable {I : Type} {g : I → Gear} {U : UFrame I}
  {X Y Z : Wire g} {ι : Type} [Fintype ι]

variable (x : Dancer ι U X)

abbrev panel := x.frame.mask

/-- Play a measurable mask, in raw section orientation. -/
structure Plays (s : Set (ι → ℝ)) (a : Cut X) : Prop where
  meas : MeasurableSet s
  sings : x.frame.v.stamp a = x.panel.mask sᶜ

variable {s t : Set (ι → ℝ)}

lemma exists_plays (hs : MeasurableSet s) : ∃ a, x.Plays s a :=
  (x.tune _ (x.fit_lo.trans (x.panel.lo_le hs.compl))
    ((x.panel.le_hi hs.compl).trans x.fit_hi)).imp fun _ => Plays.mk hs

open Classical in
def key (s : Set (ι → ℝ)) : Cut X :=
  if hs : MeasurableSet s then (x.exists_plays hs).choose else ⊥

lemma plays_key (hs : MeasurableSet s) : x.Plays s (x.key s) := by
  rw [key, dite_eq_left hs]
  exact (x.exists_plays hs).choose_spec

lemma edge_zero {a b} : edge U x.m a b = 0 ↔ x.frame.v.stamp b ≤ x.frame.v.stamp a := by
  rw [← x.frame.v.cost, (elen_faithful _).eGap_eq_zero]


variable {x} {y : Dancer ι U Y} {z : Dancer ι U Z} {a : Cut X} {c : Cut Z}

lemma Plays.edge_eq {b} (ha : x.Plays s a) (hb : x.Plays t b) :
    edge U x.m a b = ENNReal.ofReal (x.panel.size (s \ t)) := by
  rw [← x.frame.v.cost, ha.sings, hb.sings, x.panel.eGap hb.meas.compl ha.meas.compl,
    show tᶜ \ sᶜ = s \ t by ext; simp [and_comm]]
  rfl

/-- A tango with the two fast limbs at the same rate. -/
structure Beat (Q : Aperture ι) (f : Pair X Y Z)
    (x : Dancer ι U X) (y : Dancer ι U Y) (z : Dancer ι U Z)
    (m : I → ℝ) : Prop extends Tango Q f x y z where
  same : x.panel.u = z.panel.u
  input : m =ᶠ[U.f] x.m
  output : m =ᶠ[U.f] z.m
  pos : ∀ᶠ i in U.f, 0 < m i

variable {Q : Aperture ι} {f : Pair X Y Z} {m : I → ℝ}

/-- For separated support, trim the parameter cut. -/
lemma Beat.upper (b : Beat Q f x y z m)
    {r} (ha : x.Plays s a) (hc : z.Plays t c) (hr : MeasurableSet r)
    (sub : s + r ⊆ t) :
    ∃ h, y.frame.v.stamp h ≤ y.panel.mask rᶜ ∧
      ∀ d : Cut Y, d ≤ h → ∀ w, Wins U d w → cash U m w a f c = 0 := by
  obtain ⟨_, recv, split⟩ := b.bare
  obtain ⟨k, hk⟩ := y.exists_plays hr
  have rel := split.support ha.meas hr hc.meas.compl (disjoint_compl_right.mono_left sub)
  rw [← ha.sings, ← hk.sings, ← hc.sings] at rel
  obtain ⟨p, h, q, hp, hh, hq, hl⟩ := recv a k c rel
  refine ⟨h, ((y.edge_zero).mp hh).trans_eq hk.sings, fun d le w hw =>
    hw.upper ((gain_meter m b.input).trans hp) ((gain_meter m b.output).trans hq)
      (hl.mono fun i hi =>
        (((g i).c.ev.map (f i)).push_mono ((g i).g.rect_mono le_rfl (le i))).trans hi)⟩


/-- For packet prices, no extra trim is needed. -/
lemma Beat.lower (b : Beat Q f x y z m) {p d} (hd : 0 < d)
    (hp : Q.packet p d ⊆ interior x.panel.region)
    (ha : x.Plays univ a) (ht : MeasurableSet t) (hc : z.Plays tᶜ c)
    (e : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q h, 0 < h → h < δ →
      Q.packet q h ⊆ interior y.panel.region → Q.packet p d + Q.packet q h ⊆ t →
      ∀ k : Cut Y, y.Plays (Q.packet q h) k → ∀ w, Wins U k w →
        ENNReal.ofReal (x.panel.u * volume.real (Q.packet p d) * (1 - e)) ≤
          cash U m w a f c := by
  obtain ⟨T, small, pow⟩ := b.powered e he
  refine ⟨_, mul_pos T.δ_pos hd, fun q h hh thin hq sub k hk w hw =>
    hw.lower b.pos fun D hD p' r lead => ?_⟩
  obtain ⟨A, B, C, _, send, split, single⟩ := pow D _ hD light_one
  have rel := send _ _ _ lead
  rw [B.carry_mask _ hk.meas.compl _ hk.sings] at rel
  have units := A.units.trans (b.same.trans C.units.symm)
  have hp' : Q.packet p d ⊆ interior A.frame.mask.region := by
    rw [Screen.region, A.size]
    exact hp
  have hq' : Q.packet q h ⊆ interior B.frame.mask.region := by
    rw [Screen.region, B.size]
    exact hq
  have low := bounce split single units hd hh thin hp' hq' ht sub rel
  have lo := A.carry_mask _ ha.meas.compl _ ha.sings
  rw [compl_univ] at lo
  have target := C.carry_mask _ hc.meas.compl _ hc.sings
  rw [compl_compl] at target
  rw [A.units, Screen.lo, ← lo, ← target, A.frame.v.cost, C.frame.v.cost] at low
  refine le_trans (le_trans ?_ low) (add_le_add (gain_meter _ b.input.symm).le
    (gain_meter _ b.output.symm).le)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_sub_left small _)
    (mul_nonneg x.panel.u_pos.le measureReal_nonneg))

end Dancer
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
