/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Pas.PondView

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Glissando


open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {X : C.Obj}
  {I : Obj.{0}} {Y : I → H.Obj}

theorem lake (gg : g ≤ G) (S : HFinset I) [G.Light S] {c d : G.R}
    {B : ℝˢ} (gb : g.Mod B) (db : 0 ≤ d)
    {U V : X.Flag} (ub : U.box B) (vb : V.box B)
    (T W : ∀ i, (Y i).Flag) (ly : Legal Y) (lt : Legal T) (lw : Legal W)
    (cuts : ∀ t u, c * (U.cut t).leak (V.cut u) ≤ₐ[G.res g.v]
       Scale.sumOn S (fun i => ((T i).cut t).leak ((W i).cut u)) + d) :
    c * U.pondSq V ≤ₐ[G.res g.v]
       Scale.sumOn S (fun i => (T i).pondSq (W i)) +
         2 * d * (4 * |G.res B|)^2 := by
  let a := 2 * |B|
  have ma : G.Mod a := by dsimp [a]; trop
  let P := Piece.pulse (-a) a ma.neg ma 1
  have area : P.integral = 4 * |G.res B| := by
    rw [Piece.integral_pulse,mul_one]
    dsimp [a]; rtrop
  rw [← area, pow_two]
  pond t u
  rcases eq_or_ne (U.stain (Hom.id X) V t u) 0 with e | e
  · left
    rw [e,mul_zero]
    have p (v) : 0 ≤ P v := by rw [Piece.pulse_val]; split <;> simp
    apply add_nonneg
    · apply reval_nonneg
      · legal
      intro; exact Flag.bleed_nonneg_stain ..
    exact mul_nonneg (by positivity) (mul_nonneg (p _) (p _))
  obtain ⟨ht,hu,hb⟩ := U.stain_support _ V ub vb e
  have ut : -a < t ∧ t ≤ a := by dsimp [a]; trop
  have uu : -a < u ∧ u ≤ a := by dsimp [a]; trop
  right
  refine ⟨?_, by unfold Piece.Layer.bothSmall; rtrop⟩
  simp only [P,Piece.pulse_val,ite_eq_left uu,ite_eq_left ut,mul_one,Flag.stain_id,ite_eq_left ht]
  rw [mul_left_comm, reval_mul (HMeasure.count S)
    (f := fun i => ((T i).cut (u+t)).leak ((W i).cut u)), ← mul_add]
  exact (cuts _ _).mul_left_nonneg (by norm_num) (by trop only)
  legal

end OAI.NumberTheory.RankCircuits.Glissando
