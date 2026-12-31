module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Chord
import OAI.NumberTheory.Langlands.AG.WPCone

/-!
# The pin realizes the direction and loss
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} {e : Season f F} {X : D.PeakBody f}

variable {A : R.Alg}

/-- The WP boundary formula in an appropriate frame. -/
lemma boundary {x : f.land A} {z} (h : f.Represents z x) :
    ∃ g : f.line.Frame x, g.coeff (f.boundary.eval x) = z.u ^ f.w.D := by
  suffices ∃ g : (WP.line _ _).Frame (f.γ.app x),
    g.coeff ((WP.boundary _ _).eval (f.γ.app x)) = z.u ^ f.w.D by
    obtain ⟨g,eq⟩ := this; exact ⟨⟨g.coeffL⟩,eq⟩
  rw [← h.eq]
  refine ⟨z.frame h.regular,?_⟩
  change z.eval f.w ((WP.U _ _).app _ (1 : A)) = _
  erw [WP.Vec.eval_U,mul_one]

namespace Pin

variable {v : F.Vec S.Rung} (p : Pin e v)

def vec : S.LandVec F.ring :=
  landVec p.u (row p.v)

lemma coord_pivot :
    ‖p.u‖ = 1 ∨ ∃ i j, IsUnit (landCoord p.vec i j) := by
  rcases p.pivot with h | ⟨r,h⟩
  · exact Or.inl h
  obtain ⟨i,j,rfl⟩ := each_peg r
  refine Or.inr ⟨i,j,?_⟩
  rw [vec,landCoord_vec]
  exact isUnit_of_dvd_one (ball_dvd (by rw [norm_one]; exact h.ge))

lemma regular : p.vec.Regular f.w := by
  rcases p.coord_pivot with h | ⟨i,j,h⟩
  · exact WP.Vec.regular_of_u (isUnit_of_dvd_one (ball_dvd (by rw [norm_one]; exact h.ge)))
  exact WP.Vec.regular_of_v i _ h

lemma mapped (φ : F.ring ⟶ A) :
    (p.vec.map φ rfl).scale f.w (φ p.a) = (windVec e v).map φ rfl := by
  apply land_ext
  · change φ.hom p.a * φ.hom p.u = φ.hom _
    erw [← map_mul,p.dial]
    rfl
  · intro i j
    have eq := p.coord (peg i j)
    rw [weight_peg] at eq
    erw [landCoord_scale, landCoord_map, landCoord_map,windVec,vec,landCoord_vec,landCoord_vec]
    change φ.hom p.a ^ (f.b i : ℕ) * φ.hom (p.v _) = φ.hom (v _)
    erw [← map_pow,← map_mul,eq]

lemma oil_dvd (h : e.Active D.T D.N) (large : e.radius/4 ≤ stretch e p.u) :
    oilBase e ∣ p.u := by
  apply ball_dvd
  rw [oilBase_norm h, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr (p.u_ne h))]
  have a := mul_le_mul_of_nonneg_right (show f.δ ≤ f.step/4 by
    linarith only [f.δ_small,f.δ_pos]) h.L_pos.le
  apply (mul_le_mul_iff_right₀ f.W_pos).mp
  unfold Season.radius Fan.radius stretch at large
  linarith only [large, mul_le_mul_of_nonneg_left a f.W_pos.le]

end Pin

variable [VistaAPI S]

lemma Flew.rep (h : e.Active D.T D.N) {d z v x} (a : Flew X e d z v x)
    (p : Pin e v) : f.Represents p.vec (X.P.dir.app x) := by
  have : PerfectRing (env F).K R.p := inferInstanceAs (PerfectRing F.K R.p)
  have bij : Function.Bijective (f.γ.app (A:=F.ring)) := perfection.proj_bijective R.p
  obtain ⟨y,eq⟩ := bij.2 (p.vec.pt p.regular)
  have ry : f.Represents p.vec y := ⟨_,eq.symm⟩
  have r := (ry.map (env F).ι).scale (env_unit p.a (p.a_ne h))
  erw [p.mapped] at r
  have k : y = X.P.dir.app x := sepInj (VistaAPI.vista f).proper.separated
    (env F).ι (env F).inj ((perfection.proj_bijective R.p).1 (r.eq.symm.trans a.dir.eq))
  exact k ▸ ry

omit [VistaAPI S] in
lemma Flew.drift {d z v x} (a : Flew X e d z v x) :
    X.P.drift x = oilBase e :=
  congrArg (fun t => proj _ (f.gnat t)) (proj_inj (a.layer.param.trans (F.proj_coord _).symm))

open scoped OnPeak

lemma Perch.radial [Deck.PlayAPI R] (P : Perch X) (d) (h : e.Active D.T D.N)
    (hc : BoxReady e.C) {b : ℝ} (hb : 0 ≤ b) {w u} (hu : e.C.duo.Wavy b w u)
    (hn : ∀ x, 0 ≤ u x) :
    X.dome.Recedes e d u := by
  have : IsAlgClosed (env F).K := IsAlgClosed.of_ringEquiv F.K _ (RingEquiv.refl _)
  refine recedes _ _ h hc ?_ hb hu hn
  intro a a' p p' ex ev he he'
  have l := P.flew h d a.x a.vec
  have l' := P.flew h d a'.x a'.vec
  rw [P.survey h d a l, P.survey h d a' l']
  refine X.sound.radial (env F) _ _ p.vec p'.vec
    (arrives_same X.sound.layer h.nonzero l.layer (ex.symm ▸ l'.layer))
    (l.rep h p) (l'.rep h p') ?_ ?_ ?_ _ _
  · simp only [Pin.vec,ev]
    exact fun _ _ => rfl
  · exact p.coord_pivot.resolve_left (fun e => by
      rw [stretch,e,Real.log_one] at he
      linarith only [he,h.radius_pos])
  · erw [l.drift]
    exact dvd_sub (p'.oil_dvd h he') (p.oil_dvd h he)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
