module

public import OAI.NumberTheory.Langlands.ResidueGal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Guild
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
public import OAI.ArithmeticGeometry.Langlands.CpUnram
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.SenDensity

/-!
# The marking convention arising from a sector

The local dictionary from J into the change-of-label group is characterized
already on rational points: a rational matrix has local components corresponding
to its images under the embeddings, in Witt constants. Continuity and weak
approximation then force compatibility for general points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)
local notation "K" => Tilt p (Cp p)
local notation "k" => resField K

open Classical in
abbrev ground : Ground where
  p := p
  «k» := k
  periodic := CpUnram.periodic p
  n := S.n
  npos := Nat.pos_of_ne_zero (NeZero.ne _)
  E := S.Emb
  σ := l.perm

open IntermediateField

lemma bar_value {x : QpBar p} (hx : x ≠ 0) : ∃ q : ℚ, ‖x‖ = pRad p q := by
  classical
  let L := ℚ_[p.val]⟮x⟯
  have : FiniteDimensional ℚ_[p.val] L := adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral _)
  let y : L := ⟨x, mem_adjoin_simple_self _ _⟩
  let I := L →ₐ[ℚ_[p.val]] QpBar p
  let n := Fintype.card I
  let z := Algebra.norm ℚ_[p.val] y
  have norm : ‖z‖ = ‖x‖ ^ n := by
    rw [← norm_algebraMap' (𝕜 := ℚ_[p.val]) (𝕜' := QpBar p),
      Algebra.norm_eq_prod_embeddings, norm_prod]
    simp_rw [norm_apply_of_isAlgebraic _ y (Algebra.IsAlgebraic.isAlgebraic _)]
    rw [Finset.prod_const, Finset.card_univ]
    rfl
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (norm ▸ pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  have hn : n ≠ 0 := Fintype.card_ne_zero
  refine ⟨z.valuation / n, (pow_left_inj₀ (norm_nonneg _) (pRad_nonneg _ _) hn).mp ?_⟩
  rw [← norm, Padic.norm_eq_zpow_neg_valuation hz, pRad, ← Real.rpow_mul_natCast
    (Nat.cast_nonneg _), Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    neg_mul, div_mul_cancel₀ _ (by exact_mod_cast hn), ← Int.cast_neg, Real.rpow_intCast]

lemma cp_value {x : Cp p} (hx : x ≠ 0) : ∃ q : ℚ, ‖x‖ = pRad p q := by
  obtain ⟨y,h⟩ := (Cp.denseRange p).exists_dist_lt x (norm_pos_iff.mpr hx)
  rw [dist_eq_norm] at h
  let z := algebraMap (QpBar p) (Cp p) y
  have h₁ : ‖x‖ ≤ ‖z‖ := by
    have := IsUltrametricDist.norm_add_le_max (x-z) z
    rw [sub_add_cancel] at this
    exact (le_max_iff.mp this).resolve_left (not_le.mpr h)
  have e : ‖x‖ = ‖y‖ := by
    rw [← norm_algebraMap' (Cp p) y]
    apply h₁.antisymm
    have := IsUltrametricDist.norm_add_le_max (z-x) x
    rwa [sub_add_cancel, norm_sub_rev, max_eq_right h.le] at this
  rw [e]
  exact bar_value (norm_pos_iff.mp (e ▸ norm_pos_iff.mpr hx))

lemma tilt_separable (p : Nat.Primes) :
    TopologicalSpace.SeparableSpace (Tilt p (Cp p)) := by
  have : SecondCountableTopology (Tilt p (Cp p)) :=
    Tilt.isEmbedding_val.isInducing.secondCountableTopology
  infer_instance

abbrev «field» : FieldOver l.ground where
  «K» := K
  sep := tilt_separable p
  alg := ((unitBall K).subtype.comp (CpUnram.resLift p)).toAlgebra
  value {x} hx := by
    rw [← Tilt.norm_sharp]
    exact cp_value (norm_ne_zero_iff.mp (by rw [Tilt.norm_sharp]; exact norm_ne_zero_iff.mpr hx))
  approx x hx := by
    let y : unitBall K := ⟨x,hx⟩
    refine ⟨unitBall.residue K y, ?_⟩
    change ‖y - CpUnram.resLift _ (unitBall.residue K y)‖ < 1
    rw [← unitBall.residue_eq_zero,map_sub,CpUnram.residue_resLift,sub_self]
  scale := Tilt.scale p
  norm_scale := Tilt.norm_scale p
  scale_add := Tilt.scale_add p

lemma field_residue (x : unitBall K) : l.field.residue x = unitBall.residue K x := by
  rw [FieldOver.residue_eq]
  change ‖x - CpUnram.resLift _ (unitBall.residue K x)‖ < 1
  rw [← unitBall.residue_eq_zero,map_sub,CpUnram.residue_resLift,sub_self]

abbrev J := l.ground.J

open Matrix MGL

/-- Match rational points for the continuous isomorphism.
The characterization uses theta on Witt lifts of residues. -/
def Match (f : l.J ≃ₜ* AtPrime S.n F p) : Prop :=
  ∀ g : MGL S.n F, ∀ σ : S.Emb,
    GeneralLinearGroup.map (CpUnram.theta p).toRingHom
      (J.gauge (f.symm (primePart p (rat g))) σ) =
    GeneralLinearGroup.map
      ((algebraMap (QpBar p) (Cp p)).comp (l.τ.comp σ).toRingHom) g

open Classical in
def localize : l.J →* AtPrime S.n F p :=
  if h : ∃ f, l.Match f then h.choose.toMulEquiv.toMonoidHom
  else 1

@[instance_reducible]
def action := markAction l.localize

def geometry : Plaque.Geo l.J (AutoSpace S.n F) (Offset S.n F) :=
  markGeo S.n F p S.b (J.haar _ _ _ _)

abbrev roster (I : Type) [Fintype I] [DecidableEq I] : Roster where
  toGround := l.ground
  I := I

abbrev setting (I : Type) [Fintype I] [DecidableEq I] : Setting (l.roster I) where
  D := I → AutoSpace S.n F
  action := letI := l.action; Plaque.piAction _ _ _
  plaques :=
    letI := l.action
    letI := Plaque.piAction l.J (AutoSpace S.n F) I
    (l.geometry.pi I).plaques

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
