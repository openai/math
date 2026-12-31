module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Mixed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Parity
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.Properties
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge

/-!
# Projection of operations on mixed lists to parameter operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Mixed

open GlobalLanglandsGroup

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]
  (e : ClosureHom ℚ F)

/-- Global parameter of a multiset. -/
def image (S : Family F) : Param (ZF K e) :=
  (S.map fun σ => σ.cusp.coeff K e).sum

lemma image_zero : image K e 0 = 0 := by simp [image]

lemma image_cons (σ) (S) :
    image K e (σ ::ₘ S) = σ.cusp.coeff K e + image K e S := by simp [image]

lemma image_add (S T) :
    image K e (S + T) = image K e S + image K e T := by simp [image]

lemma monotone_image : Monotone (image K e) := by
  intro S T h
  obtain ⟨U, rfl⟩ := exists_add_of_le h
  rw [image_add]
  exact le_self_add

lemma image_retwist (I : Isobar F) (s) :
    image K e (retwist I s) = (I.globalParam K e).twist s := by
  induction I using Multiset.induction with
  | empty => simp [image_zero, retwist, Isobar.globalParam]
  | cons t I ih =>
    simp only [retwist, Multiset.map_cons, image_cons] at ih ⊢
    rw [ih]
    simp [Isobar.globalParam, RealCusp.coeff]

lemma single (σ : RealFactor F) :
    σ.cusp.coeff K e = ((untwist σ).globalParam K e).twist σ.cusp.exponent := by
  simp [untwist, Isobar.globalParam, RealCusp.coeff]

lemma image_dual [Stabilizers K] [WeakCorr K] (S : Family F) :
    image K e (dual S) = (image K e S).dual := by
  unfold dual
  induction S using Multiset.induction with
  | empty => simp [image_zero]
  | cons σ S ih =>
    rw [Multiset.cons_bind, image_add, ih, image_cons, image_retwist, single]
    simp [Isobar.globalParam]

variable (h : Fun.TransferCoeff K)
include h

lemma image_product (S T : Family F) :
    image K e (product S T) = image K e S * image K e T := by
  unfold product
  induction S using Multiset.induction with
  | empty => simp [image_zero]
  | cons σ S ih =>
    rw [Multiset.cons_bind, image_add, ih, image_cons, add_mul]
    congr 1
    clear ih
    induction T using Multiset.induction with
    | empty => simp [image_zero]
    | cons τ T ih' =>
      rw [Multiset.cons_bind, image_add, ih', image_cons, mul_add]
      rw [image_retwist, (h.box e _ _).eq, single K e σ, single K e τ,
        Param.twist_mul_twist, Complex.ofReal_add]

variable {e} {e' : ClosureHom ℚ E} (a : MotionArc K e e')

lemma image_restrict (S : Family F) :
    image K e' (restrictField a.f.base S) = (image K e S).comp a.map := by
  unfold restrictField
  induction S using Multiset.induction with
  | empty => simp [image_zero]
  | cons σ S ih =>
    rw [Multiset.cons_bind, image_add, ih, image_cons, Param.comp_add,
      image_retwist, ((h.base a).bc _).eq, single,
      Param.comp_twist _ _ a.map (fun _ => rfl)]

lemma image_induce (T : Family E) :
    image K e (induceField a.f.base T) = (image K e' T).ind a.map := by
  unfold induceField
  induction T using Multiset.induction with
  | empty => simp [image_zero]
  | cons σ T ih =>
    rw [Multiset.cons_bind, image_add, ih, image_cons, Param.ind_add,
      image_retwist, ((h.base a).ai _).eq, single,
      Param.twist_ind _ a.map (fun _ => rfl)]

variable [HasLoc K] [ParamCorr K] [RealCuspCorr K] [LocCompatible K] [ArchAPI K]

omit h in
variable (e) in
lemma algebraic_iff {S : Family F} : Algebraic S ↔ (image K e S).LAlg := by
  unfold Algebraic
  induction S using Multiset.induction with
  | empty => simp [image_zero, Param.lAlg_zero]
  | cons σ S ih =>
    rw [image_cons, Param.lAlg_add, ← ih, ← realCusp_lAlg K e]
    simp

variable [PeriodRings] [GeoAPI] [SatakeAPI K] {ι}

omit h [GeoAPI] [SatakeAPI K] [ArchAPI K] in
variable (e) in
lemma realizes_iff {X} {S : Family F} :
    Realizes ι X S ↔ X.Geometric ∧ Satake ι X (image K e S) :=
  and_congr Iff.rfl (joint_iff K e S)

variable (ι)

include a in
lemma field_rules [IndGeomAPI] : FieldRules ι a.f where
  res hm := by
    rw [realizes_iff K e] at hm
    rw [realizes_iff K e', image_restrict K h a]
    exact ⟨hm.1.galRes _, hm.2.res hm.1.finitelyRamified a⟩
  res_alg hs := by
    rw [algebraic_iff K e] at hs
    rw [algebraic_iff K e', image_restrict K h a]
    exact hs.res a
  ind hm := by
    rw [realizes_iff K e'] at hm
    rw [realizes_iff K e, image_induce K h a]
    exact ⟨hm.1.galInd _, hm.2.ind hm.1.finitelyRamified a⟩
  ind_alg hs := by
    rw [algebraic_iff K e'] at hs
    rw [algebraic_iff K e, image_induce K h a]
    exact hs.ind a

variable [Stabilizers K] [WeakCorr K] [Corr K] [LiftAPI K] [IsobarSatake] [GeoWeightPurity]

variable (e) in
include e in
lemma rules : Rules F ι where
  add h₁ h₂ := by
    rw [realizes_iff K e] at h₁ h₂ ⊢
    rw [image_add]
    exact ⟨h₁.1.prod h₂.1, h₁.2.prod h₂.2⟩
  dual_op h₁ := by
    rw [realizes_iff K e] at h₁ ⊢
    rw [image_dual]
    exact ⟨h₁.1.dual, h₁.2.dual⟩
  dual_alg h₁ := by
    rw [algebraic_iff K e] at h₁ ⊢
    rw [image_dual]
    exact h₁.dual
  tensor h₁ h₂ := by
    rw [realizes_iff K e] at h₁ h₂ ⊢
    rw [image_product K e h]
    exact ⟨h₁.1.tensor h₂.1, h₁.2.tensor h₂.2⟩
  tensor_alg h₁ h₂ := by
    rw [algebraic_iff K e] at h₁ h₂ ⊢
    rw [image_product K e h]
    exact h₁.mul h₂
  select {X S T} h₁ hf ht := by
    rw [realizes_iff K e] at h₁
    have hu : AutImage ι (image K e T) := (hf.lift h₁.1).select (by
      rw [h₁.2.aut_eq]
      exact monotone_image _ _ ht)
    obtain ⟨Y, hy⟩ := hu
    exact ⟨Y, (realizes_iff K e).mpr hy⟩

/-- Putting the operations together; any field hom since we can lift to arcs. -/
theorem preservation_of_inputs [IndGeomAPI] : Preservation := by
  intro p _ ι F _ _
  let e := ClosureHom.of (algebraMap ℚ F)
  refine ⟨rules ι K e h, ?_⟩
  intro E _ _ f
  obtain ⟨a, rfl⟩ := MotionArc.exists_arc K e (ClosureHom.of (algebraMap ℚ E)) f
  exact field_rules ι K h a

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Mixed
