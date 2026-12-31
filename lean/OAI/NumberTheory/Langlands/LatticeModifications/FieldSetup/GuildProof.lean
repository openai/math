module

public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Level
import OAI.NumberTheory.Langlands.LatticeModifications.RepIntegral
import OAI.NumberTheory.Langlands.MGL.Level

/-! The local stabilizers give our compact-open factorization of the level. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Rep Matrix MGL _root_.Topology Filter

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

private lemma registered (g) :
    S.registerGuild p g = (S.shearP p)⁻¹ *
      S.triple (coeffP F p).toRingHom (weave _ g) * S.shearP p := by
  change _ * S.Wp p _ * _ = _
  rw [recipe_p, primePart_insertPrime]

private lemma unitVolume (g) : (S.registerGuild p g).val.det = 1 := by
  let v := (Adele.padic p.val)
  have d : (S.Wp p (insertPrime g)).val.det = 1 := by
    change (v.mapMatrix (S.W (insertPrime g)).val).det = 1
    rw [← RingHom.map_det, recipe_det, map_one]
  change ((S.shearP p)⁻¹ * S.Wp p (insertPrime g) * S.shearP p).val.det = 1
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, d, mul_one,
    ← det_mul, Units.inv_mul, det_one]

private lemma mem_local (g) : g ∈ S.Kp p ↔ Whole (S.registerGuild p g) :=
  ⟨fun h => h.1, fun h => ⟨h, Rep.whole_inv h (by rw [unitVolume, norm_one])⟩⟩

public lemma recipe_level (g) (p : Nat.Primes) :
    Whole ((S.shearP p)⁻¹ * S.Wp p g * S.shearP p) ↔
      primePart p g ∈ S.Kp p := by
  rw [mem_local, registered, recipe_p]

open scoped Matrix.Norms.Operator

private lemma registered_embedding :
    IsClosedEmbedding (fun g => (S.registerGuild p g).val) := by
  let x := S.shearP p
  let y := x⁻¹
  let h : Matrix S.Main S.Main ℚ_[p.val] ≃ₜ Matrix S.Main S.Main ℚ_[p.val] := {
    toFun d := y.val * d * x.val
    invFun d := x.val * d * y.val
    left_inv d := by
      dsimp only
      rw [← mul_assoc x.val, ← mul_assoc x.val, Units.mul_inv, one_mul,
        mul_assoc, Units.mul_inv, mul_one]
    right_inv d := by
      dsimp only
      rw [← mul_assoc y.val, ← mul_assoc y.val, Units.inv_mul, one_mul,
        mul_assoc, Units.inv_mul, mul_one]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  simp_rw [registered]
  exact h.isClosedEmbedding.comp ((S.closed_triple (coeffP F p) (coeff_injective ..)).comp
    (weave _).isClosedEmbedding)

private lemma compact_matrix_box {α ι : Type} [TopologicalSpace α] {B : Set α} (h : IsCompact B) :
    IsCompact {d : Matrix ι ι α | ∀ i j, d i j ∈ B} :=
  show IsCompact {d : ι → ι → α | ∀ i, d i ∈ {x | ∀ j, x j ∈ B}} from
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => h

private lemma local_topology :
    IsCompact (S.Kp p : Set (AtPrime S.n F p)) ∧
    IsOpen (S.Kp p : Set (AtPrime S.n F p)) := by
  let B := Metric.closedBall (0 : ℚ_[p.val]) 1
  let M : Set (Matrix S.Main S.Main ℚ_[p.val]) := {d | ∀ i j, d i j ∈ B}
  have e : (S.Kp p : Set (AtPrime S.n F p)) = (fun g => (S.registerGuild p g).val) ⁻¹' M := by
    ext
    simp [M, B, mem_local, Whole]
  rw [e]
  constructor
  · apply (S.registered_embedding p).isCompact_preimage
    exact compact_matrix_box (isCompact_closedBall ..)
  · refine IsOpen.preimage (S.registered_embedding p).continuous ?_
    unfold M
    simp_rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage
      (show Continuous (fun d : Matrix S.Main S.Main ℚ_[p.val] => d i j) by fun_prop)

private lemma local_principal (h : S.tilt = none ∨ ¬ p.val ∣ S.conductor) (t) :
    t ∈ S.Kp p ↔ ∀ v, t v ∈ levelAt S.n S.conductor v.1.toPlace := by
  have e := (S.recipe_level (insertPrime t) p).symm.trans (S.principal_level p h _)
  change _ ↔ ∀ v, (primePart p (insertPrime t)) v ∈ levelAt S.n S.conductor v.1.toPlace at e
  rwa [primePart_insertPrime] at e

private lemma good (h : ¬ p.val ∣ S.conductor) :
    S.Kp p = AtPrime.maxK S.n F p := by
  have u : ‖(S.conductor : ℚ_[p.val])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (p.property.coprime_iff_not_dvd.mpr h)
  ext t
  rw [local_principal S p (.inr h)]
  constructor
  · exact fun hg v _ => levelAt_le_maxK _ (hg v)
  · intro hg v
    rw [mem_levelAt]
    refine ⟨hg _ (Set.mem_univ v), fun i j => ?_⟩
    rw [← map_natCast (algebraMap ℚ_[p.val] v.1.Comp), norm_algebraMap', u, Matrix.sub_apply,
      sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (norm_le_one_of_mem_maxK (hg _ (Set.mem_univ v)) _ _) (by simp [one_apply]; split <;> simp))

private lemma member (g) :
    g ∈ S.b ↔ arch g = 1 ∧ ∀ p, primePart p g ∈ S.Kp p := by
  unfold b
  cases h : S.tilt with
  | none =>
      dsimp
      rw [mem_levelK_iff, mem_finGL_iff_arch]
      simp_rw [fun p => local_principal S p (.inl h)]
      exact and_congr Iff.rfl ⟨fun hg p v => hg v.1, fun hg v => hg v.p ⟨v,rfl⟩⟩
  | some _ =>
      exact and_congr Iff.rfl Subgroup.mem_iInf

private lemma bad_finite : {p : Nat.Primes | p.val ∣ S.conductor}.Finite :=
  ((Set.finite_Iic S.conductor).preimage
    (Subtype.val_injective (p := Nat.Prime)).injOn).subset
      (fun _ h => Nat.le_of_dvd S.hb h)

private lemma good_eventually : ∀ᶠ v : FinPlace F in cofinite, ¬ v.p.val ∣ S.conductor := by
  rw [eventually_cofinite]
  refine (S.bad_finite.biUnion (fun p _ => FinPlace.finite_over F p)).subset ?_
  exact fun v h => Set.mem_iUnion₂.mpr ⟨v.p, not_not.mp h, rfl⟩

private lemma compact : IsCompact (S.b : Set (MGL S.n (Adele F))) := by
  have closed : IsClosed (S.b : Set (MGL S.n (Adele F))) := by
    change IsClosed {g | g ∈ S.b}
    simp_rw [member, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq continuous_arch continuous_const).inter (isClosed_iInter fun p => ?_)
    exact (S.local_topology p).1.isClosed.preimage (continuous_primePart p)
  let V : ∀ v : Place F, Set (MGL S.n v.Comp)
    | .infinite _ => {1}
    | .finite v => (fun g : AtPrime S.n F v.p => g ⟨v,rfl⟩) '' (S.Kp v.p : Set (AtPrime S.n F v.p))
  have hc (v) : IsCompact (V v) := by
    cases v with
    | infinite => exact isCompact_singleton
    | finite v => exact (S.local_topology v.p).1.image (continuous_apply _)
  have he : ∀ᶠ v : Place F in cofinite, V v ⊆ maxK S.n v.Comp := by
    rw [Place.eventually_iff_finite]
    filter_upwards [S.good_eventually] with v hv
    rintro _ ⟨t,ht,rfl⟩
    rw [S.good _ hv] at ht
    exact ht ⟨v,rfl⟩ (Set.mem_univ _)
  apply (isCompact_box hc he).of_isClosed_subset closed
  intro g hg
  obtain ⟨ha, hf⟩ := (S.member _).mp hg
  rintro (_ | v)
  · exact ⟨_, hf _, rfl⟩
  · exact congrFun ha v

private lemma accessible :
    IsOpen ((S.b.comap (FinGL S.n F).subtype) : Set (FinGL S.n F)) := by
  have h : ∀ᶠ g : FinGL S.n F in 𝓝 1,
      ∀ p ∈ {q : Nat.Primes | q.val ∣ S.conductor}, primePart p g.val ∈ S.Kp p := by
    rw [eventually_all_finite S.bad_finite]
    intro p _
    apply ((continuous_primePart p).comp continuous_subtype_val).continuousAt.eventually
    refine (S.local_topology p).2.mem_nhds ?_
    change primePart p 1 ∈ S.Kp p
    rw [map_one]
    exact Subgroup.one_mem _
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  filter_upwards [h, (isOpen_finLevel S.n F S.hb.ne').mem_nhds (Subgroup.one_mem _)] with g hg hk
  refine (S.member g.val).mpr ⟨mem_finGL_iff_arch.mp g.property, fun p => ?_⟩
  by_cases hp : p.val ∣ S.conductor
  · exact hg p hp
  rw [S.local_principal p (.inr hp)]
  exact fun v => mem_levelK.mp hk _

public lemma recipe_guild : S.Guild where
  le := S.b_le
  compact := S.compact
  isOpen := S.accessible
  mem := S.member
  good := S.good

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
