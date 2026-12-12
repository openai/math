module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.Gamma
public import OAI.NumberTheory.Transcendence.Groups.RSys.TranslationFibers
public import OAI.NumberTheory.Transcendence.MumfordTate.K.Polynomiality
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Principal
public import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Group.Commutator

/-!
# Detection and structure of levels

Characterizing level membership by the action on fractions of
the period algebra. First a general lemma for a projection of
systems; then use intersection with the given level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MvPolynomial

universe u

variable {K : IntermediateField ℚ ℂ} {I : Type u}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
variable {z : ℂ} {f d : MvPolynomial (Bool × n × n) K}

lemma mem_palg_iff : z ∈ X.palg ↔ ∃ p : MvPolynomial (Bool × n × n) K,
    aeval (glEntries X.P) p = z := by
  rw [palg, matrixAlg_eq_adjoin_glEntries, ← aeval_range]
  rfl

lemma fractions : z ∈ X.pfld ↔ ∃ f d, X.IsFraction z f d := by
  rw [mem_pfld_iff]
  constructor
  · rintro ⟨a,b,h,rfl⟩
    obtain ⟨f,e⟩ := mem_palg_iff.mp a.prop
    obtain ⟨d,e'⟩ := mem_palg_iff.mp b.prop
    exact ⟨f,d,e' ▸ h,by rw [e, e']⟩
  · rintro ⟨f,d,h,e⟩
    exact ⟨⟨_, mem_palg_iff.mpr ⟨f,rfl⟩⟩, ⟨_, mem_palg_iff.mpr ⟨d,rfl⟩⟩, h,e.symm⟩

namespace IsFraction

lemma mem (hz : X.IsFraction z f d) : z ∈ X.pfld :=
  fractions.mpr ⟨_,_,hz⟩

private lemma criterion (hx : X.Generic) (hy : Y.GeneratedBy X)
    {F D : GL n ℂ → ℂ} (hf : EquivariantOver K F) (hd : EquivariantOver K D)
    (fr : Regular F) (dr : Regular D) (hz : D X.P ≠ 0 ∧ F X.P / D X.P = z) :
    (∀ x ∈ X.torsor, ∀ g ∈ hy.proj.ker, F (x * g.val) * D x = F x * D (x * g.val)) ↔
    z ∈ Y.pfld := by
  let E (x g : GL n ℂ) := F (x * g) * D x = F x * D (x * g)
  have e (σ : ℂ ≃ₐ[Y.pfld] ℂ) :
      E X.P (hy.relJump σ).val.val ↔ σ z = z := by
    have hσ := (fixes_algEquiv σ).of_tower K
    dsimp only [E]
    rw [GeneratedBy.relJump_val, P_mul_jump, ← hf _ hσ, ← hd _ hσ,
      ← hz.2, map_div₀, div_eq_div_iff ((map_ne_zero _).mpr hz.1) hz.1]
    rfl
  constructor
  · intro h
    refine isRationalPoint_iff_mem.mp fun σ hσ => (e hσ.algEquiv).mp
      (h X.P X.P_mem_torsor _ (hy.relJump hσ.algEquiv).prop)
  intro h x hx' g hg
  have hP : Set.univ ⊆ {g : hy.proj.ker | E X.P g.val.val} := by
    have r : Regular (fun g : hy.proj.ker => X.P * g.val.val) :=
      regular_const.mul (regular_subtype_val.comp regular_subtype_val)
    rw [← hy.zClosure_range_relJump hx]
    exact zClosure_minimal (Set.range_subset_iff.mpr fun σ => (e σ).mpr
      (fixes_algEquiv σ ⟨z, h⟩))
      (((fr.comp r).mul regular_const).zClosed_eq (regular_const.mul (dr.comp r)))
  suffices zClosureOver K {X.P} ⊆ {x | E x g.val} from this (hx.ge hx')
  have r : Regular (fun x => x * g.val) := regular_id.mul regular_const
  refine zClosure_minimal (Set.iUnion₂_subset fun σ hσ => ?_)
    (((fr.comp r).mul dr).zClosed_eq (fr.mul (dr.comp r)))
  rw [Set.image_singleton, Set.singleton_subset_iff]
  obtain ⟨g',hg',ee⟩ := hy.definedOver_image_proj_ker.of_rat K _ hσ.symm
    (Set.mem_image_of_mem _ hg)
  dsimp only [E, Set.mem_ofPred_eq]
  rewrite [← twist_twist_symm σ g.val, ← twist_mul, ← ee, ← hf _ hσ, ← hd _ hσ, ← hf _ hσ, ← hd _ hσ,
      ← twist_mul, ← twist_mul]
  apply congrArg
  exact (hP (Set.mem_univ (⟨g', hg'⟩ : hy.proj.ker)))

lemma invariantFraction_ker (hz : X.IsFraction z f d) (hx : X.Generic)
    (hy : Y.GeneratedBy X) :
    X.InvariantFraction hy.proj.ker f d ↔ z ∈ Y.pfld := by
  exact criterion hx hy (equivariantOver_glEntries.mv_aeval _) (equivariantOver_glEntries.mv_aeval _)
    (regular_glEntries.mv_aeval _) (regular_glEntries.mv_aeval _) hz

end IsFraction

variable {c : ℕ}

lemma gamma_connected [StructureTheory] (X : RSys K I n) (c : ℕ) :
    ZConnected (SetLike.coe (X.gamma c)) := by

  apply zInducing_subtype_val.zConnected_image.mp
  change ZConnected (SetLike.coe ((X.gamma c).map X.group.subtype))
  rw [map_subtype_gamma]
  exact X.zClosed_group.zConnected_radical.lowerCentralSeries _

namespace Pred

variable {p : Pred K I} [StructureTheory]

theorem HasIntersection.field_level (hp : p.HasIntersection) (hX : p X)
    (hy : Y.GeneratedBy X) (hk : hy.proj.ker = X.gamma c) :
    X.pfld ⊓ (p.level c).periodField = Y.pfld ∧
      IntermediateField.LinearDisjointOver Y.pfld X.pfld (p.level c).periodField := by
  have hi := hp.intersect X.tensorClosed_principal (hp.tensor_closed.level c)
    (hp.tensor_closed.principal_le hX) (p.level_le c)
  rw [pfld, pfld, ← periodField_principal, ← periodField_principal,
    ← hp.tensor_closed.inf_level hX hy hk]
  exact ⟨hi.field_inf, hi.field_ld⟩

variable [IntersectionTheory.{u}] [Chevalley]

theorem GenericCategory.detects (hp : p.GenericCategory) (hX : p X) : DetectsLevels p X where
  gamma_closed := X.gamma_closed
  fractions _ := fractions
  algebraic c z hz := by
    refine ⟨fun ha => ?_, fun hm => isAlgebraic_algebraMap (A := ℂ)
      (⟨_, hm⟩ : (p.level c).periodField)⟩
    obtain ⟨_, Y, hy, hk⟩ := X.exists_level_quotient c
    have hi := hp.hasIntersection.field_level hX hy hk
    apply hi.2.le_right
    apply hy.mem_pfld_of_isAlgebraic (hp.generic hX) (hk ▸ X.gamma_connected c) hz
    by_contra ht
    have hind : AlgebraicIndependent Y.pfld (fun _ : Unit => z) :=
      algebraicIndependent_unique_type_iff.mpr ht
    exact algebraicIndependent_unique_type_iff.mp
      (hi.2.algebraicIndependent_left hind (fun _ => hz)) ha
  invariant c z f d hz := by
    obtain ⟨_, Y, hy, hk⟩ := X.exists_level_quotient c
    rw [← hk, hz.invariantFraction_ker (hp.generic hX) hy,
      ← (hp.hasIntersection.field_level hX hy hk).1]
    exact and_iff_right hz.mem
  regular c z hz := by
    rw [← hp.hasIntersection.contract (hp.toTensorClosed.level c) (p.level_le c)]
    exact and_iff_right (matrixAlg_le_periodRing hX hz)

theorem Weighted.levels {h} (hp : p.Weighted h) (hg : p.GenericCategory) : p.Levels h where
  tensor_closed := hp.toTensorClosed.level
  pure_part := hp.level_zero
  monotone := p.monotone_level
  exhaustive := hp.iSup_level
  exists_variables := FreeAbovePure.tower (hp.freeAbovePure hg) _ (hp.toTensorClosed.level)
    hp.level_zero p.monotone_level hp.iSup_level
  detects _ _ _ _ := hg.detects

end Pred
end OAI.NumberTheory.Transcendence.Groups.RSys
