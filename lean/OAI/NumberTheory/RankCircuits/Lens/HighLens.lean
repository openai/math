/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.LensProjection
public import OAI.NumberTheory.RankCircuits.Lens.Projection
public import OAI.NumberTheory.RankCircuits.Lens.Quote
public import OAI.NumberTheory.RankCircuits.Lens.VLRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station.HighProjection
variable {z : Station} {g : Scale} {s t H : Slot} {p : HPrime} {k : ℕˢ}

private theorem bracket (rd : HitReads s t g) (p : HPrime) (k : ℕˢ)
    (m M price : ℝˢ)
    (lo : hitCost' s t p k * m ≤ₐ[g.v] t.b * price)
    (hi : t.a * price ≤ₐ[g.v] hitCost s t p k * M) :
    t.ShareBracket g m M (t.t / ((p.num ^ k)*s.t)) (price / (s.t * p.log)) := by
  have inv : g.Mod (s.t * p.log)⁻¹ := by trop
  have i0 : 0 ≤ (s.t * p.log)⁻¹ := by trop
  have e : (s.t * p.log)⁻¹ * hitCost s t p k = 1 + t.t / ((p.num ^ k)*s.t) := by
    unfold hitCost
    field_simp [s.t_pos.ne',p.log_pos.ne']
  have e' : (s.t * p.log)⁻¹ * hitCost' s t p k = 1 - t.t / ((p.num ^ k)*s.t) := by
    unfold hitCost'
    field_simp [s.t_pos.ne',p.log_pos.ne']
  refine ⟨by trop only [one_le_num_pow p k], ?_, ?_⟩
  · rw [← e',mul_assoc,div_eq_inv_mul,mul_left_comm t.b]
    exact lo.mul_left_nonneg i0 inv
  · rw [← e,mul_assoc,div_eq_inv_mul,mul_left_comm t.a]
    exact hi.mul_left_nonneg i0 inv

variable {X : z.C.Obj} {Y Z : z.H.Obj}
variable {P : RadialView X} {v : z.mat → X ⟶ₕ X} {R : X.Sub → Y.Sub}
variable {θ : ℝˢ} {E : RadialView Y} {f : ℕˢ → Y ⟶ₕ Y} {q : Y ⟶ₕ Z}
variable (a : z.HighProjection s t p k E f q)
include a


theorem upper_dim (r : RadialModel z.B R H P E)
    {i : ℕˢ} (fare : hitCost s t p k ≤ₐ[z.sharp.v] z.fare p i)
    (U : X.Sub) :
    (q.image (R U)).dim ≤ (R (P.spread t U)).leak (f i).range :=
  r.project_upper a.slice (a.upper fare) U

theorem lower_dim (r : RadialModel z.B R H P E)
    {i : ℕˢ} (fare : z.fare p i ≤ₐ[z.sharp.v] hitCost' s t p k)
    (U : X.Sub) :
    (R (P.hard t U)).leak (f i).range ≤ (q.image (R U)).dim :=
  r.project_lower (a.lower fare) U

theorem quote (v' : VLModel z H p θ P v R E f)
    (r : t.RadSub H)
    (gd : g ≤ z.d) (rd : HitReads s t g) (mp : g.Mod p.log)
    {U : X.Sub} (um : g.Mod U.dim.val) (st : ScalarStableFor z v g U) :
    P.HighQuote g s t p k U (q.image (R U)).dim.val := by
  have tm : g.Mod θ := by trop only [v'.error,mp,r.t,rd]
  have dm (V : X.Sub) (le : V.dim ≤ U.dim) : g.Mod V.dim.val := by
    rtrop only [um,V.dim_nonneg,le]
  apply bracket rd
  · by_cases c : 0 ≤ hitCost' s t p k
    · have fare := z.step_approx v'.has c
      have cm : g.Mod (hitCost' s t p k) := by trop only [rd,mp,one_le_num_pow p k]
      have l := (v'.fee_range (U := P.hard t U) gd tm cm c fare r inf_le_right
        (dm _ (Obj.Sub.dim_mono inf_le_left)) (st.slice_inf v'.action gd t.a t.b)).1
      exact l.trans (AlmostLE.of_le (mul_le_mul_of_nonneg_left
        (a.lower_dim v'.toRadialModel (z.step_sharp v'.has c).le U) t.b_pos.le))
    · apply AlmostLE.of_le
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge c) (Obj.Sub.dim_nonneg _))
        (mul_nonneg t.b_pos.le (Obj.Sub.dim_nonneg _))
  · have c := (hitCost_pos s t p k).le
    have fare := z.step_approx v'.has c
    have cm : g.Mod (hitCost s t p k) := by trop only [rd,mp,one_le_num_pow p k]
    have h := (v'.fee_range (U := P.spread t U) gd tm cm c fare r (Hom.image_le_range ..)
      (dm _ (Hom.dim_image_le ..)) (st.slice_image v'.action gd t.a t.b)).2
    refine AlmostLE.trans (AlmostLE.of_le ?_) h
    exact mul_le_mul_of_nonneg_left (a.upper_dim v'.toRadialModel (z.step_sharp v'.has c).symm.le U) t.a_pos.le

/-- Even without stability assumptions the projection is short. -/
theorem roll_le (sh : VLShape z H p θ E f) (hot : E.On H.a H.b) (r : t.RadSub H) :
    Y.rollIm (4 * z.G.res (hitDepth s t p)) ≤ q.ker := by
  let i := z.step p (hitCost s t p k)
  have fare : z.fare p i =ₐ[z.sharp.v] hitCost s t p k :=
    z.step_sharp sh.has (hitCost_pos ..).le
  have mi : z.d.Mod (z.fare p i) := by trop only [fare,a.pairing.cost_mod]
  apply le_trans (Y.rollIm_anti _) ((sh.roll_le hot mi).trans (a.upper fare.symm.le))
  have dG : z.d ≤ z.G := by trop only
  have hc := a.pairing.cost_mod.mono dG
  have hd := a.pairing.depth_mod.mono dG
  have he : z.G.res (z.fare p i) = z.G.res (hitCost s t p k) := by
    rtrop only [fare,mi,hc]
  have ht : z.G.Mod θ := by trop only [sh]
  have ha : z.G.Mod H.a⁻¹ := by trop only [sh.live]
  have h4 : z.G.Mod 4 := by trop only
  rw [sh.live.inRange.hrate,he,← Scale.res_add hc ht,← Scale.res_mul (hc.add ht) ha,
    ← Scale.res_ofNat 4 (G := z.G),← Scale.res_mul h4 hd,
    Scale.res_le_iff ((hc.add ht).mul ha) (h4.mul hd),← div_eq_mul_inv]
  exact AlmostLE.of_le (a.pairing.high_depth r sh.error.2)

theorem lip (v' : VLModel z H p θ P v R E f)
    (r : t.RadSub H) (U V : X.Sub) :
    (q.image (R U)).leak (q.image (R V)) ≤ (4 * z.G.res (hitDepth s t p)) * U.leak V :=
  v'.leak_image (a.roll_le v'.toVLShape v'.hot r) (by rtrop only [a.pairing.depth_mod]) U V

end Station.HighProjection
end OAI.NumberTheory.RankCircuits.Square
