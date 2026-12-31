module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Skill
import OAI.NumberTheory.Langlands.LatticeModifications.Amplify

/-!
# Charging a flash to an ordinary offer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Campaign Sampling AG

namespace Ordnance

private lemma clipped {M V d b t : ℝ} {x : EReal} (hx : x ≠ ⊥) (ht : 0 < t)
    (hb : b ≤ 0) (hc : d ≤ M + V) :
    min b ((clip M x + V - d) / t) =
      clip b (↑(t⁻¹) * x + ↑(t⁻¹ * (V - d))) := by
  have ok : b ≤ (M + V - d) / t :=
    hb.trans (div_nonneg (sub_nonneg.mpr hc) ht.le)
  induction x with
  | bot => contradiction
  | coe x =>
    rw [clip_coe, ← EReal.coe_mul, ← EReal.coe_add,clip_coe]
    have eq : t⁻¹ * x + t⁻¹ * (V-d) = (x+V-d)/t := by ring
    rw [eq]
    rcases le_total x M with h | h
    · rw [min_eq_right h]
    rw [min_eq_left h, min_eq_left ok, min_eq_left]
    exact ok.trans (by gcongr)
  | top =>
    rw [EReal.mul_top_of_pos (by exact_mod_cast inv_pos.mpr ht), EReal.top_add_coe,
      clip_top,clip_top,min_eq_left ok]

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {C : Scene S F} {t : unitBall F.K}
  {A : Ordnance S} {X : A.Rig} {h : A.Active C t} {cal : X.M.Calibrated X.r t C}
  {s : X.farm.special.gd.Pixel} {Z : Set (X.M.space F.ring)} {J : EPicR s.gd}
  {L : EPicR X.farm.special.gd} {ℓ : Lens C}

local notation "prices" => X.M.post X.r t C

lemma shot
    (k : X.M.accepts X.r t C L ℓ)
    {d} (bounded : Sticker.Bounded (prices d))
    {g : Sticker A.D.plaques C.Strings}
    (loc : ∀ a (f : C.Framed), g a f.strings < prices d a f.strings →
      (h.play X cal).pt a f 0 ∈ Z)
    {r : ℝ} (hr : 0 < r)
    (cost : r • J - EPicR.pull s.map (L - X.farm.cl d) ∈ s.gd.weak)
    {δ : ℝ} (hd : 0 < δ) {ν} (hn : ν ≤ δ/2) :
    ℓ.Shot (shop (h.play X cal) (X.fees C t) s Z J)
      (prices d) g r δ (δ/2/r) ν := by
  obtain ⟨hpos,e,rfl,hv⟩ := k
  intro a W M hw hM challenge
  let b := -(δ/2/r)
  have hb : b ≤ 0 := neg_nonpos.mpr (by positivity)
  have rb : r*b = -(δ/2) := by rw [mul_neg,mul_div_cancel₀ _ hr.ne']
  obtain ⟨x,hx⟩ := challenge.low
  have xl : ℓ.fuse W M x - prices d a x < r * (b - δ/2/r) := by
    rw [mul_sub,rb,mul_div_cancel₀ _ hr.ne']
    linarith
  refine ⟨b,rb ▸ neg_le_neg hn, ?_, x, xl⟩
  constructor
  · obtain ⟨B,hB⟩ := bounded
    use min b ((0-B)/r)
    rintro _ ⟨y,rfl⟩
    exact min_le_min_left _ (div_le_div_of_nonneg_right (sub_le_sub
      ((le_max_right ..).trans (challenge.floor y))
      ((le_abs_self _).trans (hB a y))) hr.le)
  · have hp := inv_pos.mpr hr
    let v := r⁻¹ • (e-d)
    refine ⟨_,_,_,_,⟨v,rfl,rfl⟩,⟨_,hpos,hw.scale hp⟩,?_,?_⟩
    · change J - EPicR.pull s.map (X.farm.hrz _ + X.farm.cl v) ∈ s.gd.weak
      unfold v
      rw [map_smul, ← smul_neg, map_smul, map_smul, ← smul_add, map_sub, ← add_sub_assoc, map_smul]
      have hw := PointedCone.smul_mem s.gd.weak hp.le cost
      rw [smul_sub, inv_smul_smul₀ hr.ne'] at hw
      exact hw
    · intro f
      have hx' : W f.strings ≠ ⊥ :=
        (hw.bound.imp fun y hy => hy f.strings).elim fun _ hy =>
          ((EReal.bot_lt_coe _).trans_le hy).ne'
      rw [Lens.fuse,clipped hx' hr hb ((le_max_left ..).trans (hM _))]
      change _ = clip _ (_ + ↑(prices v a f.strings))
      rw [map_smul, map_sub, ← hv a]
      rfl
  · intro f hf
    obtain hf | hf := min_lt_iff.mp hf
    · exact (lt_irrefl _ hf).elim
    apply loc
    exact ((le_max_left ..).trans (challenge.floor _)).trans_lt
      (sub_neg.mp (by simpa using (div_lt_iff₀ hr).mp (hf.trans_le hb)))

lemma flashes
    (k : X.M.accepts X.r t C L ℓ)
    {d} (bounded : Sticker.Bounded (prices d))
    {g : Sticker A.D.plaques C.Strings}
    (loc : ∀ a (f : C.Framed), g a f.strings < prices d a f.strings →
      (h.play X cal).pt a f 0 ∈ Z)
    {r : ℝ} (hr : 0 < r)
    (cost : r • J - EPicR.pull s.map (L - X.farm.cl d) ∈ s.gd.weak) :
    ℓ.Flashes (shop (h.play X cal) (X.fees C t) s Z J) (prices d) g r :=
  fun _ hd => ⟨_,by positivity,_,by positivity,shot k bounded loc hr cost hd le_rfl⟩

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
