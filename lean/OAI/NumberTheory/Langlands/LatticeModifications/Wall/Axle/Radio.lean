module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.PilotLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Outreach
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TuneNear

/-!
# Radio and flight laws via Tubes
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}



open Scene _root_.OAI.NumberTheory.Langlands.Witt

public lemma realized (S : Shape R) : FlightLaw S where
  realized C := C.pilot_bijective.2

variable {F : FieldOver R.toGround} {C C' : Scene S F} (x : C.Tune F.osc) (y : C'.Tune F.osc)

private lemma red (h : x.toFramed.pilot.badge = y.toFramed.pilot.badge)
    (n : ℤ) : x.RedNear y n := by
  intro i
  have e := congrArg (fun b => b.g i) h
  rw [Framed.pilot_g, Framed.pilot_g, FieldOver.residueFrame, Gauge.map_comp_apply,
    Gauge.map_comp_apply] at e
  have e' := Gauge.map_injective (Laurent.map (p := R.p) F.resEquiv.symm.toRingHom).injective e
  change Gauge.map (Frame.red ..) (x.close i) = Gauge.map _ (y.close i) at e'
  rw [_root_.map_sub, ← Gauge.matrix_map, ← Gauge.matrix_map, e', sub_self]
  exact MatFamily.zero_fil _

private lemma echo {s δ : ℝ} {n : ℕ} (le : δ ≤ s)
    (h : Agrees (mixed F s n) x.toFramed.data y.toFramed.data) :
    x.DataMod y (F.mixed δ n) := by
  have drop : mixed F s n ≤ F.mixed δ n := sup_le_sup_right (F.osc.bracket_anti le) _
  constructor
  · intro i j
    refine Gauge.Congr.mono ?_ drop
    exact congrArg (fun z : S.Matrices _ => (z i).before j) h
  · intro i
    refine Gauge.Congr.mono ?_ drop
    exact congrArg (fun z : S.Matrices _ => (z i).last) h

/-- Denominator bound near a given string, allowing change of scene. -/
private def Budget (o : C.Strings) (r s : ℝ) (b : ℤ) : Prop :=
  ∀ {δ}, 0 < δ → δ ≤ s → ∀ {A : Scene S F} (x : A.Tune F.osc), A.TagsNear C δ →
  CrossNear (.const (r * δ)) x.toFramed.strings o → x.Denom δ b

variable [TubeAPI]

private lemma armor (S : Shape R) (b : ℤ) :
    ∃ n, ∀ {F : FieldOver R.toGround} {C : Scene S F} {o : C.Strings} {r s : ℝ},
      Budget o r s b → Stiff o r s n := by
  obtain ⟨n,hn⟩ := TubeAPI.compare S b 0
  refine ⟨n, ?_⟩
  intro F C o r s hb y A x tags badge mix δ pos le near
  let X : A.Tune F.osc := x
  let Y : C.Tune F.osc := y
  have t := tags.mono le
  rcases near with hx|hy
  · obtain ⟨_,-,-,g⟩ := hn pos t (hb pos le X t hx)
      (echo Y X le mix.symm) (red Y X badge.symm _)
    exact g.symm
  · obtain ⟨_,-,-,g⟩ := hn pos t.symm (hb pos le Y (.refl _ _) hy)
      (echo X Y le mix) (red X Y badge _)
    exact g

public lemma broadcastLaw (S : Shape R) : RadioLaw S where
  sharp {F C} o s := by
    obtain ⟨x,rfl⟩ := C.strings_surjective o
    obtain ⟨b,hb⟩ := TubeAPI.extend (show C.Tune F.osc from x) s 1 one_pos
    obtain ⟨n,hn⟩ := armor S b
    refine ⟨n, hn ?_⟩
    intro δ pos le A y tags near
    exact hb y pos le tags.symm (fun i => near.symm.lat i _)
  coast P r hr := by
    obtain ⟨b,hb⟩ := extendRadio P.coast r hr
    obtain ⟨n,hn⟩ := armor S b
    refine ⟨n, fun F s => hn ?_⟩
    intro δ pos le A x tags near
    exact hb x pos tags near

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
