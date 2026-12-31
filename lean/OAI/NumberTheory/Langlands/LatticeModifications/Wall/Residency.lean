module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.WallTune
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc.Pool

/-! # A tune gives an algebraic family of marks

Over the residue of an oscillator, we get marks via reduction of frames.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space CategoryTheory Shape _root_.OAI.NumberTheory.Langlands.Witt
open scoped RingTheory

namespace Osc

variable {G : Ground} {F : FieldOver G} {Q : Osc F}
  {A : G.Alg} (r : Q.poolBall ⟶ A) [PerfectRing A G.p]

def Fades : Prop := ∀ x, Q.pnBall x < 1 → r x = 0

namespace Fades

open ArithmeticGeometry.Langlands

variable {r} (h : Fades r)

def send : Q.Frame →+* Laurent G.p A :=
  Frame.liftAt 1 (Laurent.map r.hom.toRingHom) (by
    intro a ha
    apply Laurent.ext_digit
    intro i
    rw [Laurent.digit_map,Laurent.digit_zero]
    apply h
    rw [← pRad_zero (p := G.p)]
    exact lt_of_le_of_lt (Laurent.mem_bracket.mp ha i) (pRad_lt_pRad.mpr zero_lt_one))

lemma send_of (x) : h.send (Frame.of x) = Laurent.map r.hom.toRingHom x := by
  rw [send,Frame.liftAt_of]

lemma send_zero {x : Q.Frame} (hx : x ∈ Frame.ideal G.p Q.B 1) :
    h.send x = 0 := Frame.liftAt_eq_zero _ _ _ hx

lemma send_alg (x) : h.send (algebraMap Q.W Q.Frame x) =
    Laurent.of (WittVector.map r.hom.toRingHom x) := by
  rw [Frame.algebraMap_eq,send_of,Laurent.map_of]

lemma send_frob (x) : h.send (Frame.frob x) = Laurent.frob (h.send x) := by
  refine Frame.hom_ext_at 1 (h.send.comp Frame.frob.toRingHom)
    (Laurent.frob.toRingHom.comp h.send) ?_ ?_ ?_ x
  · intro y hy
    have hp : 1 ≤ (G.p : ℝ) * 1 := by
      rw [mul_one]
      exact_mod_cast (Fact.out : G.p.Prime).one_lt.le
    exact h.send_zero (Frame.ideal_anti hp (Frame.frob_mem_ideal.mpr hy))
  · intro y hy; rw [RingHom.comp_apply,h.send_zero hy,map_zero]
  · intro a; change h.send (Frame.frob _) = Laurent.frob (h.send _)
    rw [Frame.frob_of,send_of,send_of]; exact Laurent.ext_digit (by simp)


lemma send_eval (f : Hom Q F.osc) (g : A ⟶ G.home)
    (e : r ≫ g = f.poolBallMap ≫ F.red) :
    (Laurent.map g.hom.toRingHom).comp h.send =
      F.residueFrame.comp f.frame := RingHom.ext (Frame.hom_ext_at 1 _ _ (by
        intro y hy; rw [RingHom.comp_apply,h.send_zero hy,map_zero]) (by
        intro y hy
        have hz : f.frame y ∈ Frame.ideal G.p F.K (1*1) := Frame.map_ideal f.depthBound hy
        rw [RingHom.comp_apply,FieldOver.residueFrame,RingHom.comp_apply,
          Frame.red_eq_zero (mul_pos zero_lt_one zero_lt_one) hz,map_zero]) (by
        intro a
        rw [RingHom.comp_apply,send_of, RingHom.comp_apply, Hom.frame, Frame.map_of,
          FieldOver.residueFrame_of, ← RingHom.comp_apply, ← Laurent.map_comp,
          ← RingHom.comp_apply (Laurent.map F.residue.toRingHom), ← Laurent.map_comp]
        exact congrArg (fun z => Laurent.map z a) (congrArg (fun f => f.hom.toRingHom) e)))


include h in
lemma send_tag (t : Tag G.p Q.B) :
    WittVector.map r.hom.toRingHom t.α = G.p := by
  obtain ⟨s,hs,ht⟩ := t.deep
  have hp : 1 < (G.p : ℝ) := by exact_mod_cast (Fact.out : G.p.Prime).one_lt
  rw [← map_natCast (WittVector.map r.hom.toRingHom) G.p,
    ← sub_eq_zero, ← map_sub]
  refine WittVector.ext_digit fun i => ?_
  rw [WittVector.map_digit,WittVector.zero_digit]
  apply h
  rw [← pRad_zero (p := G.p)]
  exact lt_of_le_of_lt (Witt.mem_bracket.mp ht i)
    (pRad_lt_pRad.mpr (div_pos hs (Real.log_pos hp)))

end Fades
end Osc


namespace Scene
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F) {Q : Osc F}
  {A : R.Alg} [PerfectRing A R.p] {r : Q.poolBall ⟶ A} (h : Osc.Fades r)

def residueFamilyMap (i) : (C.overTags Q i).Hom (S.rationalTags A i) where
  base := WittVector.map r.hom.toRingHom
  ambient := h.send
  square := h.send_alg
  tag j := h.send_tag (C.overTag Q ⟨i,j⟩)
  perm := rfl
  frobA a := by ext; exact map_pow _ _ _
  frob := h.send_frob

namespace Tune
variable {C} (x : C.Tune Q)

def penthouse : S.atlas ⊤ Q.poolBall :=
  (S.fullAtlasEquiv _).symm x.data

def resident : Badge S A :=
  Score.badge (fun i => (x i).map (C.residueFamilyMap h i))


lemma resident_data :
    (x.resident h).data = (S.atlas ⊤).map r x.penthouse := by
  apply S.full_bijective.1
  rw [S.full_map]
  change (S.fullAtlasEquiv _) ((S.fullAtlasEquiv _).symm _) =
    Matrices.map _ ((S.fullAtlasEquiv _) ((S.fullAtlasEquiv _).symm _))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

lemma penthouse_eval (f : Q.Hom F.osc) :
    (S.atlas ⊤).map f.poolBallMap x.penthouse = (x.map f).toFramed.pilot.data := by
  apply S.full_bijective.1
  rw [S.full_map,Framed.pilot_full]
  change Matrices.map _ ((S.fullAtlasEquiv _) ((S.fullAtlasEquiv _).symm _)) = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma resident_eval (f : Q.Hom F.osc) (g : A ⟶ R.home)
    (e : r ≫ g = f.poolBallMap ≫ F.red) :
    (x.resident h).map g = (x.map f).toFramed.pilot.badge := by
  refine Badge.ext ?_ (funext fun i => ?_)
  · change (S.atlas ⊤).map g _ = _
    rw [resident_data,← Space.map_comp,e,Space.map_comp,penthouse_eval,Pilot.red]
  · exact congrArg (fun φ => Gauge.map φ (x i).close) (h.send_eval f g e)

end Tune
end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
