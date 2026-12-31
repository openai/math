module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.ScalarDescent
import OAI.NumberTheory.Langlands.MGL.WeakApprox

/-! Topological group dictionary and its uniqueness. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt Rep
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

local notation "mg" => GeneralLinearGroup.map

private def scan (g : AtPrime S.n F p) (σ : S.Emb) : MGL S.n (CpUnram p) :=
  mg (l.sound σ).toRingHom (g (l.above σ))

private lemma scan_rat (g : MGL S.n F) (σ : S.Emb) (i j) :
    (scan l (primePart p (rat g)) σ).val i j = l.sender (σ (g.val i j)) :=
  l.sound_rat σ _

private lemma scan_cont (σ : S.Emb) (i j) :
    Continuous (fun g => (scan l g σ).val i j) :=
  (l.isometry_sound σ).continuous.comp
    ((Units.continuous_val.comp (continuous_apply (l.above σ))).matrix_elem i j)

private lemma scan_frob (g) (σ : S.Emb) (i j) :
    Laurent.frob ((scan l g σ).val i j) = (scan l g (l.perm σ)).val i j := by
  induction g using (dense_prime_rat _ _ _).induction_on with
  | hp => exact isClosed_eq (Laurent.continuous_frob.comp (scan_cont l σ i j)) (scan_cont ..)
  | ih => rw [scan_rat, scan_rat, frob_sender, perm_apply]

private def probe : AtPrime S.n F p →* l.J where
  toFun g := J.mk (scan l g) (by
    funext σ
    obtain ⟨σ,rfl⟩ := l.perm.surjective σ
    rw [Gauge.shiftMap_apply, Equiv.symm_apply_apply]
    exact Units.ext (Matrix.ext fun i j => scan_frob ..))
  map_one' := J.ext (funext fun σ => map_one (mg (l.sound σ).toRingHom))
  map_mul' g h := J.ext (funext fun σ =>
    map_mul (mg (l.sound σ).toRingHom) (g _) (h _))

private lemma probe_entry (g) (σ) (i j) :
    (J.gauge (probe l g) σ).val i j = l.sound σ ((g (l.above σ)).val i j) := rfl

private lemma probe_bij : Function.Bijective (probe l) := by
  constructor
  · intro g h e
    funext v
    obtain ⟨σ,rfl⟩ := l.above_surjective v
    refine Units.ext (Matrix.ext fun i j => (l.isometry_sound σ).injective ?_)
    rw [← probe_entry, ← probe_entry, e]
  · intro x
    choose m hm using fun i j => l.descend_sound _ (fun σ => J.fixed_entry x σ i j)
    let M v := of (fun i j => m i j v)
    have e (σ) : (l.sound σ).toRingHom.mapMatrix (M (l.above σ)) =
        (J.gauge x σ).val := Matrix.ext (fun i j => hm i j σ)
    have hd (v) : (M v).det ≠ 0 := by
      obtain ⟨σ,rfl⟩ := l.above_surjective v
      intro hz
      apply (GeneralLinearGroup.det (J.gauge x σ)).ne_zero
      change (J.gauge x σ).val.det = 0
      rw [← e, ← RingHom.map_det, hz, map_zero]
    exact ⟨fun v => .mkOfDetNeZero _ (hd v), J.ext (funext fun σ => Units.ext (e σ))⟩

private def testProbe : AtPrime S.n F p ≃ₜ* l.J :=
  let f := MulEquiv.ofBijective (probe l) (probe_bij l)
  { f with
    continuous_toFun := by
      let : NontriviallyNormedField (CpUnram p) := {
        (inferInstance : NormedField (CpUnram p)) with
        non_trivial := ⟨(p.val : CpUnram p)⁻¹, by
          rw [norm_inv, Laurent.norm_p, inv_inv]
          exact_mod_cast p.property.one_lt⟩ }
      change Continuous (probe l)
      apply J.embedding_gauge.continuous_iff.mpr
      change Continuous (scan l)
      refine continuous_pi fun σ => ?_
      apply glVal_open.isEmbedding.continuous_iff.mpr
      exact continuous_matrix fun i j => scan_cont l σ i j
    continuous_invFun := by
      refine continuous_pi fun v => glVal_open.isEmbedding.continuous_iff.mpr
        (continuous_matrix fun i j => ?_)
      obtain ⟨σ,rfl⟩ := l.above_surjective v
      apply (l.isometry_sound σ).isEmbedding.continuous_iff.mpr
      refine (J.continuous_entry σ i j).congr (fun x => ?_)
      change (J.gauge x σ).val i j = l.sound σ ((f.symm x (l.above σ)).val i j)
      rw [← probe_entry, show probe l (f.symm x) = x from f.apply_symm_apply x] }

private lemma matches_probe : l.Match (testProbe l).symm := by
  intro g σ
  refine Units.ext (Matrix.ext fun i j => ?_)
  change CpUnram.theta p ((scan l (primePart p (rat g)) σ).val i j) = _
  rw [scan_rat, theta_sender]
  rfl

private lemma same_probe (f) (hf : l.Match f) (g) :
    f.symm g = testProbe l g := by
  induction g using (dense_prime_rat _ _ _).induction_on with
  | hp => exact isClosed_eq f.symm.continuous (testProbe l).continuous
  | ih g =>
      refine J.ext (funext fun σ => glMap_injective (CpUnram.theta p).toRingHom
        (RingHom.injective _) ?_)
      exact (hf g σ).trans (matches_probe l g σ).symm

lemma local_match : ∃ f, l.Match f :=
  ⟨_, matches_probe l⟩

lemma sound_localize (x) (σ) :
    mg (l.sound σ).toRingHom (l.localize x (l.above σ)) = J.gauge x σ := by
  rw [localize, dite_eq_left (local_match l)]
  let f := (local_match l).choose
  change J.gauge (testProbe l (f x)) σ = _
  rw [← same_probe l f (local_match l).choose_spec, f.symm_apply_apply]

private lemma sound_fil (x) :
    (Gauge.matrix (J.gauge x)).Fil 0 ↔
      ∀ v i j, ‖(l.localize x v).val i j‖ ≤ 1 := by
  rw [l.above_surjective.forall]
  refine forall_congr' fun σ => forall_congr' fun i => forall_congr' fun j => ?_
  change ((J.gauge x σ).val i j).Fil 0 ↔ _
  rw [← l.sound_localize, Laurent.fil_iff_norm_le, Laurent.radius_coe, neg_zero, zpow_zero]
  change ‖l.sound σ ((l.localize x (l.above σ)).val i j)‖ ≤ 1 ↔ _
  rw [(l.isometry_sound σ).norm_map_of_map_zero (map_zero _)]

lemma sound_unit (x) :
    l.localize x ∈ AtPrime.maxK S.n F p ↔ x ∈ J.unit .. := by
  simp only [AtPrime.maxK, Subgroup.mem_pi, Set.mem_univ, forall_true_left,
    MGL.mem_maxK_iff, forall_and, J.mem_unit, Gauge.Bounded, neg_zero]
  rw [← map_inv J.gauge, l.sound_fil, l.sound_fil, map_inv]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
