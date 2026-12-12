module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFPivot
import OAI.NumberTheory.Transcendence.Deep.Gauss.Overfield

/-!
# Galois on the annulus and its endpoint field
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K
local notation "D" => Raw p

section

variable {Y : Type*} [NormedCommRing Y] [CompleteSpace Y]

private lemma act_ex (j : D →+* Y) (hd : DenseRange j)
    (hn : ∀ (g : GQp p) x, ‖j (Raw.act g x)‖ = ‖j x‖) :
    ∃ _ : MulSemiringAction (GQp p) Y, IsIsometricSMul (GQp p) Y ∧
      ∀ (g : GQp p) x, g • j x = j (Raw.act g x) := by
  choose f hi he using fun g => Gauss.exists_iso_extension j hd (j.comp (Raw.act g)) (hn g)
  simp only [RingHom.comp_apply] at he
  have iso (g) := AddMonoidHomClass.isometry_of_norm (f g) (hi g)
  let action : MulSemiringAction (GQp p) Y := {
    smul g y := f g y
    one_smul y := by
      change f 1 y = y
      exact hd.induction_on y (isClosed_eq (iso _).continuous continuous_id)
        (fun _ => by rw [he,Raw.act_one])
    mul_smul g h y := by
      change f (g*h) y = f g (f h y)
      exact hd.induction_on y
        (isClosed_eq (iso _).continuous ((iso g).continuous.comp (iso h).continuous))
        (fun _ => by rw [he,he,he,Raw.act_mul])
    smul_zero g := map_zero (f g)
    smul_add g := map_add (f g)
    smul_one g := map_one (f g)
    smul_mul g := map_mul (f g) }
  exact ⟨action, ⟨iso⟩, he⟩

end

variable (p) in
lemma qp_comm {X Y : Type*} [NormedRing X] [NormedRing Y] [NormedAlgebra ℚ_[p] X]
    [NormedAlgebra ℚ_[p] Y] (f : X →+* Y) (hf : Continuous f) (x) :
    f (algebraMap ℚ_[p] X x) = algebraMap ℚ_[p] Y x := by
  refine (Padic.denseRange_ratCast p).induction_on x (isClosed_eq
    (hf.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)) ?_
  exact DFunLike.congr_fun (RingHom.ext_rat
    ((f.comp (algebraMap ℚ_[p] X)).comp (algebraMap ℚ ℚ_[p]))
    ((algebraMap ℚ_[p] Y).comp (algebraMap ℚ ℚ_[p])))

private lemma smul_comm_of_cont {Y : Type*} [NormedRing Y] [NormedAlgebra ℚ_[p] Y]
    [MulSemiringAction (GQp p) Y] [ContinuousConstSMul (GQp p) Y] :
    SMulCommClass (GQp p) ℚ_[p] Y := by
  constructor
  intro g x y
  let f := MulSemiringAction.toRingHom (GQp p) Y g
  change f (x • y) = x • f y
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,qp_comm p f (continuous_const_smul g)]

open IsUltrametricDist

namespace Frame

variable (M : Frame p)

private lemma norm_lo_act (g : GQp p) (x) :
    ‖M.lo (M.inc (Raw.act g x))‖ = ‖M.lo (M.inc x)‖ := by
  let j := M.lo.comp M.inc
  have h (x) : ‖j (Raw.act g (Raw.inc x))‖ = ‖j (Raw.inc x)‖ := by
    rw [Raw.act_inc]
    change ‖M.lo (M.inc _)‖ = ‖M.lo (M.inc _)‖
    rw [M.val,M.val,M.R.valB_actB]
  obtain ⟨n,a,e⟩ := Raw.repr_den x
  have hn := norm_ne_zero_iff.mpr ((Raw.unit_den.map j).ne_zero)
  have ha := h a
  rw [← e, map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
    norm_mul,norm_pow,h _,norm_mul,norm_pow] at ha
  exact mul_right_cancel₀ (pow_ne_zero n hn) ha

private lemma actL :
    ∃ _ : MulSemiringAction (GQp p) M.L, IsIsometricSMul (GQp p) M.L ∧
      ∀ (g : GQp p) x, g • M.lo (M.inc x) = M.lo (M.inc (Raw.act g x)) :=
  act_ex (M.lo.comp M.inc).toRingHom (M.dense_lo.comp M.density M.continuous_lo) M.norm_lo_act

@[no_expose] instance : MulSemiringAction (GQp p) M.L := M.actL.choose
instance : IsIsometricSMul (GQp p) M.L := M.actL.choose_spec.1

lemma act_lo_inc (g : GQp p) (x) :
    g • M.lo (M.inc x) = M.lo (M.inc (Raw.act g x)) := M.actL.choose_spec.2 g x

instance : SMulCommClass (GQp p) ℚ_[p] M.L := smul_comm_of_cont

private lemma actA :
    ∃ _ : MulSemiringAction (GQp p) M.A, IsIsometricSMul (GQp p) M.A ∧
      ∀ (g : GQp p) x, g • M.inc x = M.inc (Raw.act g x) :=
  act_ex M.inc.toRingHom M.density (fun g x => by
    change ‖M.inc _‖ = ‖M.inc _‖
    rw [M.norm_A, M.norm_A, M.norm_lo_act, M.hi_inc, Raw.φ_act,M.norm_lo_act,M.hi_inc])

@[no_expose] instance : MulSemiringAction (GQp p) M.A := M.actA.choose
instance : IsIsometricSMul (GQp p) M.A := M.actA.choose_spec.1

lemma act_inc (g : GQp p) (x) :
    g • M.inc x = M.inc (Raw.act g x) := M.actA.choose_spec.2 g x

instance : SMulCommClass (GQp p) ℚ_[p] M.A := smul_comm_of_cont

lemma lo_act (g : GQp p) (x) : M.lo (g • x) = g • M.lo x :=
  M.density.induction_on x (isClosed_eq (M.continuous_lo.comp (continuous_const_smul g))
    ((continuous_const_smul g).comp M.continuous_lo)) (fun _ => by rw [act_inc,act_lo_inc])

lemma hi_act (g : GQp p) (x) : M.hi (g • x) = g • M.hi x :=
  M.density.induction_on x (isClosed_eq (M.continuous_hi.comp (continuous_const_smul g))
    ((continuous_const_smul g).comp M.continuous_hi)) (fun _ => by
      rw [act_inc,hi_inc,hi_inc,Raw.φ_act,act_lo_inc])

lemma act_of (g : GQp p) (x) : g • M.of x = M.of (actB g x) := by
  rw [of_eq,of_eq,act_inc,Raw.act_inc]

/-! ### Continuity

Start on integral Teichmüller elements. Their orbits in L are continuous mod p by
the carry estimate. This implies continuity to all precision by taking p-th roots.
Density finishes.
-/

lemma norm_it (a : T) : ‖M.lo (M.teich (emb a))‖ ≤ 1 := by
  rw [teich_emb,M.val_of]; exact M.R.valB_le_one _

lemma act_it (g : GQp p) (a) :
    g • M.lo (M.teich (emb a)) = M.lo (M.teich (emb (actTilt g a))) := by
  rw [teich_emb,teich_emb, ← M.lo_act,M.act_of,actB_teich]

private def ico (a : T) : integers M.L := ⟨_,M.norm_it a⟩

private lemma mod_p (a b : T) (h : ‖emb a - emb b‖ ^ M.R.r ≤ (p : ℝ)⁻¹) :
    (p : integers M.L) ∣ M.ico a - M.ico b := by
  obtain ⟨x,e⟩ := Ainf.red_eq.mp
    (show Ainf.red (Ainf.teich a - Ainf.teich b) = Ainf.red (Ainf.teich (a-b)) by
      rw [map_sub,Ainf.red_teich,Ainf.red_teich,Ainf.red_teich])
  rw [dvd_iff_norm_le]
  change ‖M.lo (M.teich (emb a)) - M.lo (M.teich (emb b))‖ ≤ ‖(p : M.L)‖
  rw [norm_p,M.teich_emb,M.teich_emb, ← map_sub, ← map_sub,
    sub_eq_iff_eq_add.mp e,map_add,map_mul,map_natCast,map_add,map_mul,map_natCast]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [norm_mul,norm_p,M.val_of]
    exact mul_le_of_le_one_right (by positivity) (M.R.valB_le_one _)
  · rwa [← M.teich_emb,M.norm_lo_teich,map_sub]

private lemma ico_root (g : GQp p) (a : T) :
    M.ico (actTilt g (Tilt.shift 1 a)) ^ p = M.ico (actTilt g a) := by
  apply Subtype.ext
  change (M.lo (M.teich (emb _))) ^ p = M.lo (M.teich (emb _))
  rw [← map_pow, ← map_pow, ← map_pow, ← map_pow,Tilt.shift_one_pow]

private lemma ico_mod (g : GQp p) (a : T) (n : ℕ) : ∀ᶠ g' in 𝓝 g,
    (p : integers M.L)^n ∣ M.ico (actTilt g' a) - M.ico (actTilt g a) := by
  have hp := primeFacts p
  have base (b : T) : ∀ᶠ g' in 𝓝 g, (p : integers M.L) ∣ M.ico (actTilt g' b) - M.ico (actTilt g b) := by
    have hc : ContinuousAt (fun g' => ‖emb (actTilt g' b) - emb (actTilt g b)‖ ^ M.R.r) g :=
      ((continuous_actTilt b).continuousAt.sub continuousAt_const).norm.rpow_const (Or.inr M.R.pos.le)
    have lt : ‖emb (actTilt g b) - emb (actTilt g b)‖ ^ M.R.r < (p : ℝ)⁻¹ := by
      rw [sub_self,norm_zero,Real.zero_rpow M.R.pos.ne']; exact inv_pos.mpr hp.2.2.1
    filter_upwards [hc.eventually (gt_mem_nhds lt)] with g' h
    exact M.mod_p _ _ h.le
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih (Tilt.shift 1 a), base (Tilt.shift 1 a)] with g' h h'
    rw [← M.ico_root g', ← M.ico_root g,
      ← sub_add_cancel (M.ico (actTilt g' (Tilt.shift 1 a))) (M.ico (actTilt g (Tilt.shift 1 a)))]
    apply hp.1.dvd_add_pow_sub_pow_of_dvd
    · refine dvd_trans ?_ (pow_dvd_pow _ hp.1.two_le)
      rw [sq,pow_succ]; exact mul_dvd_mul h h'
    · rw [pow_succ']; exact mul_dvd_mul_left _ h

lemma cont_teich_L (a : F) : Continuous (fun g : GQp p => g • M.lo (M.teich a)) := by
  have h (b : T) : Continuous (fun g : GQp p => g • M.lo (M.teich (emb b))) := by
    refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (primeFacts p).2.2.2
    filter_upwards [M.ico_mod g b n] with g' h
    rw [dist_eq_norm,M.act_it,M.act_it]
    rw [dvd_iff_norm_le,norm_pow,show ‖(p : integers M.L)‖ = _ from norm_p p M.L] at h
    exact h.trans_lt hn
  obtain ⟨x,y,hy,e⟩ := IsFractionRing.div_surjective T a
  have ny := (map_ne_zero_iff _ emb_inj).mpr (nonZeroDivisors.ne_zero hy)
  have nz (g : GQp p) : g • M.lo (M.teich (emb y)) ≠ 0 :=
    ((((isUnit_iff_ne_zero.mpr ny).map M.teich).map M.lo).map
      (MulSemiringAction.toRingHom (GQp p) M.L g)).ne_zero
  exact ((h x).div (h y) nz).congr (fun g => (div_eq_iff (nz g)).mpr (by
    rw [← smul_mul',← map_mul,← map_mul,← (div_eq_iff ny).mp e]))

instance : ContinuousSMul (GQp p) M.L := by
  refine continuousSMul_of_denseRange
    (M.dense_lo.comp M.dense_poly.denseRange_val M.continuous_lo) ?_
  rintro ⟨_,s,a,rfl⟩
  change Continuous fun g => g • M.lo (M.poly s a)
  simp only [poly,map_sum,Finset.smul_sum]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((M.cont_teich_L (a i)).const_smul (pc p i)).congr fun g => by
    rw [mon_eq,map_smul,smul_comm g]; rfl

instance : ContinuousSMul (GQp p) M.A := by
  have hi : Isometry (fun x => (M.lo x, M.hi x)) :=
    Isometry.of_dist_eq fun x y => by
      rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,dist_eq_norm,
        ← map_sub, ← map_sub,M.norm_A]
  refine ⟨hi.isEmbedding.isInducing.continuous_iff.mpr ?_⟩
  simp only [Function.comp_def,M.lo_act,M.hi_act]
  exact (continuous_fst.smul (M.continuous_lo.comp continuous_snd)).prodMk
    (continuous_fst.smul (M.continuous_hi.comp continuous_snd))

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
