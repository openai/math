module

public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Basic
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Analytic

/-!
# Arrows on site profiles

Monodromy, stability, and special columns giving the cable arrows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
open Matrix Holonomy MovingFlags Filter Topology
variable {I : Type} {u : Ultrafilter I} {K S : LogScale u} {n : ℕ}
variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {t s : I → Holonomy.Site p ι}

lemma mono_arrow (mid : IntermediateScale K S) (ht : ControlledProfile K n t) (hs : ControlledProfile K n s)
    {g : I → LoopFamily p ι} (tw : ∀ᶠ i in u, s i = (t i).twist (g i)) :
    (day u n s).ScaledArrow K.tall S (day u n t)
      (matrixGerm u fun i => (rho n (g i)).val) := by
  apply paired_arrow mid hs.guard ht.guard
  have a : (matrixGerm u fun i => (rho n (g i)).val).map (glow u) =
      (linearGerm u fun i => GeneralLinearGroup.map (Int.castRingHom ℂ) (rho n (g i))).val := rfl
  rw [a, basis, basis, ← Units.val_mul, ← linearGerm_mul]
  rw [linearGerm_congr (b := fun i => (cmp n (t i))⁻¹) ?_, sub_self]
  · exact LogScale.All.zero
  · filter_upwards [tw] with i hi
    rw [hi,cmp_twist,_root_.mul_inv_rev,mul_inv_cancel_left]

omit [DecidableEq ι] in
def RapidlyClose (K : LogScale u) (t s : I → Holonomy.Site p ι) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ i in u, dist (t i).z (s i).z ≤ Real.exp (-C * K.height i)

open scoped Matrix.Norms.Operator in
lemma stable_arrow (mid : IntermediateScale K S)
    {r} (ht : Tendsto t u (𝓝 r)) (hs : Tendsto s u (𝓝 r))
    (shy : RapidlyClose K t s) :
    (day u n t).ScaledArrow K.tall S (day u n s) 1 := by
  apply paired_arrow mid (calm ht).guard (calm hs).guard
  rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul]
  intro a b
  let f (x : Holonomy.Site p ι) := (cmp n x)⁻¹.val a b
  have hf : AnalyticAt ℂ (fun z => f (r.go z)) r.z := by
    simp only [f, GeneralLinearGroup.coe_inv]
    exact ((analytic_cmp_go n r).op_inv (Holonomy.cmp _ _).isUnit).op_apply a b
  obtain ⟨L,D,hD,lip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  apply (K.tiny_seqGerm (fun i => f (t i) - f (s i))).mpr
  intro C pos
  have good : ∀ᶠ x in 𝓝 r, x.z ∈ D ∧ r.go x.z = x :=
    ((Holonomy.Site.continuous_z.tendsto r).eventually hD).and r.go_z_near
  have shift : Tendsto (fun i => Real.exp (K.height i)) u atTop :=
    Real.tendsto_exp_atTop.comp K.grows
  filter_upwards [ht.eventually good, hs.eventually good, shy (C+1) (by positivity),
    shift.eventually (eventually_ge_atTop (L:ℝ))] with i hi hi' h le
  calc
    _ ≤ L * dist (t i).z (s i).z := by
      simpa only [hi.2,hi'.2,← dist_eq_norm] using lip.dist_le_mul _ hi.1 _ hi'.1
    _ ≤ Real.exp (K.height i) * Real.exp ((-(C+1)) * K.height i) := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma cable_arrow (w v : Ix n ι → ℤ)
    (column : ∀ᶠ i in u, (cmp n (t i)).val *ᵥ (Int.castRingHom _ ∘ v) = Pi.single emptyIx 1) :
    (paired (fun _ => 0) 1).Arrow K S (day u n t)
      (matrixGerm u (fun _ => vecMulVec v w)) := by
  have h : Specialization.PreservesFlag (fun _ => 0) deg
      ((basis u n t)⁻¹.val * (matrixGerm u (fun _ => vecMulVec v w)).map (glow u) * 1) := by
    intro a b lt
    have ne : a ≠ emptyIx := by
      rintro rfl
      simp only [deg_emptyIx] at lt
      omega
    have mapc : (vecMulVec v w).map (Int.castRingHom ℂ) =
        vecMulVec (Int.castRingHom _ ∘ v) (Int.castRingHom _ ∘ w) := by
      ext; exact map_mul (Int.castRingHom _) _ _
    rw [Matrix.mul_one,basis,linearGerm_inv,inv_inv,linearGerm_val]
    change (matrixGerm u (fun i => (cmp n (t i)).val) * matrixGerm u (fun _ => (vecMulVec v w).map (Int.castRingHom ℂ))) _ _ = _
    rw [← matrixGerm_mul, matrixGerm_apply]
    apply Germ.coe_eq.mpr
    filter_upwards [column] with i hi
    rw [mapc,mul_vecMulVec, hi, vecMulVec_apply, Pi.single_eq_of_ne ne, zero_mul]
  refine Profile.Arrow.strict ?_ ?_ h h
  · intro a b
    exact K.log.sub_of_bounded (x := fun _ => vecMulVec v w a b) _ (.of_forall fun _ => le_rfl)
  · intro a b lt
    change ((deg a : ℤ) - ↑(0:ℕ) < 0) at lt
    omega

omit [DecidableEq ι] in
lemma shy_of_mist (b : ∀ᶠ i in u, dist (t i).z (s i).z ≤ Real.exp (-mist K i)) :
    RapidlyClose K t s := by
  have g : Tendsto (fun i => √(K.log.height i)) u atTop := Real.tendsto_sqrt_atTop.comp K.log.grows
  intro C _
  filter_upwards [b,g.eventually (eventually_ge_atTop C), K.grows.eventually (eventually_ge_atTop 0)]
    with i hi ge pos
  apply hi.trans
  rw [mist, neg_mul, mul_comm C]
  gcongr

structure BoundedDisks (K : LogScale u) (n : ℕ) (g : I → ℂ → Holonomy.Site p ι) : Prop where
  disk : ∀ᶠ i in u, SiteDisk (g i)
  calm : ∀ z : DiscPoints I, ControlledProfile K n (fun i => g i (z i))

lemma safe_wander (K : LogScale u) (n : ℕ) (s : Holonomy.Site p ι) :
    ∃ (g : I → ℂ → Holonomy.Site p ι) (w : I → Holonomy.Site p ι → Circle), BoundedDisks K n g ∧
      ∀ t : I → Holonomy.Site p ι, Tendsto t u (𝓝 s) →
        Tendsto (fun i => g i (w i (t i))) u (𝓝 s) ∧ RapidlyClose K (fun i => g i (w i (t i))) t := by
  obtain ⟨g,w,⟨C,hc,maps⟩,hd,reach⟩ := wander (fun i => Real.exp (-mist K i))
    (fun _ => Real.exp_pos _) (Real.tendsto_exp_neg_atTop_nhds_zero.comp (mist_grows K)) s
  refine ⟨g,w,⟨.of_forall hd,?_⟩, fun t ht => ⟨(reach t ht).1, shy_of_mist (reach t ht).2⟩⟩
  intro z
  obtain ⟨a,_,lim⟩ := hc.ultrafilter_le_nhds' (u.map (fun i => g i (z i)))
    (show ∀ᶠ i in u, g i (z i) ∈ C from .of_forall fun i => maps i (z i).property)
  exact calm (s := a) lim

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
