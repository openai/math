module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.LogFrame
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.SplitStrict

/-!
# Generic log chart of excellent model pieces

Model to generic fiber: the map of global sections is localization
at the nonzero integers on rings and pulls back the log submonoid.
Thus it is strict. On the remaining leg (generic global to stalk),
strictness comes from the split-boundary result.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Prelog

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B} {f : A →+* B}

lemma Hom.strict_clear (φ : P.Hom Q f)
    (i : Function.Injective (f ∘ P.α))
    (j : Function.Injective Q.α) (h : Q.IsLog)
    (pull : ∀ a, f a ∈ Set.range Q.α → a ∈ Set.range P.α)
    (clear : ∀ b, ∃ a d, IsUnit (f d) ∧ f a = b * f d) : φ.IsStrict := by
  rw [IsStrict.iff_lift_bijective h]
  constructor
  · intro x y e
    obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj x
    obtain ⟨n,v,rfl⟩ := (P.push f).assoc_surj y
    have e' := congrArg Q.α e
    rw [comm, comm, RingHom.id_apply, RingHom.id_apply, map_mul, map_mul,
      IsLog.α_unit, IsLog.α_unit, α_toAssoc, α_toAssoc] at e'
    change f (P.α m) * ↑u = f (P.α n) * ↑v at e'
    rw [assoc_eq]
    obtain ⟨a,d,hd,ha⟩ := clear (u/v : Bˣ)
    have hua : IsUnit (f a) := ha.symm ▸ (u/v).isUnit.mul hd
    have lift (a) (h' : IsUnit (f a)) :=
      pull a ⟨h.unit h'.unit, (h.α_unit _).trans h'.unit_spec⟩
    obtain ⟨t,rfl⟩ := lift a hua
    obtain ⟨s,rfl⟩ := lift d hd
    have eq : ↑u * f (P.α s) = ↑v * f (P.α t) := by
      rw [ha, ← mul_assoc, ← Units.val_mul, mul_div_cancel]

    refine ⟨t,s,hua,hd,?_,eq⟩
    apply i
    rw [Function.comp_apply, Function.comp_apply, map_mul, map_mul, map_mul, map_mul]
    apply v.isUnit.mul_right_inj.mp
    rw [mul_left_comm, ← eq, ← mul_assoc, e']
    ac_rfl
  · intro y
    obtain ⟨a,d,hd,ha⟩ := clear (Q.α y)
    obtain ⟨m,rfl⟩ := pull a ⟨y * h.unit hd.unit, by
      rw [map_mul, h.α_unit, hd.unit_spec, ha]⟩
    refine ⟨(P.push f).toAssoc.map m * (P.push f).assoc_isLog.unit (hd.unit⁻¹), j ?_⟩
    rw [comm, RingHom.id_apply, map_mul, IsLog.α_unit, α_toAssoc]
    change f (P.α m) * _ = _
    rw [ha, mul_assoc]
    exact (congrArg (Q.α y * ·) (hd.unit.mul_inv)).trans (mul_one _)

end OAI.NumberTheory.Transcendence.Prelog

namespace OAI.NumberTheory.Transcendence.IntegralSearch.Frame

open LogSch

abbrev denominators (A : Type) [CommRing A] :=
  Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)

section

variable {M B : LogSch} {m : B ⟶ M} {p : M.X ⟶ Sp ℤ} {q : B.X ⟶ Sp ℚ}

lemma loc_glob [IsAffine M.X] (sq : IsPullback m.hom q p gen) :
    letI := m.globMap.ring.toAlgebra
    IsLocalization (denominators M.glob.A) B.glob.A := by
  let e := Scheme.ΓSpecIso (.of ℤ)
  let e' := Scheme.ΓSpecIso (.of ℚ)
  let β := e'.inv ≫ q.appTop ≫ B.gamma.toCommRingCatIso.hom
  let : Algebra ℚ B.glob.A := β.hom.toAlgebra
  let := m.globMap.ring.toAlgebra
  apply (Algebra.isLocalization_iff_isPushout _ ℚ).mpr
  apply CommRingCat.isPushout_iff_isPushout.mp
  refine (isPushout_appTop_of_isPullback sq).of_iso e M.gamma.toCommRingCatIso
    e' B.gamma.toCommRingCatIso ?_ (Scheme.ΓSpecIso_naturality _)
    (ConcreteCategory.hom_ext _ _ (fun _ => (glob_natural m _).symm)) ?_
  · apply (cancel_epi e.inv).mp
    apply CommRingCat.hom_ext
    exact Subsingleton.elim (α := ℤ →+* M.glob.A) _ _
  · exact (e'.hom_inv_id_assoc _).symm

lemma strict_glob [IsAffine M.X] (sq : IsPullback m.hom q p gen)
    [IsSchemeTheoreticallyDominant m.hom]
    (im : M.log.Injective) (ib : B.log.Injective)
    (pull : ∀ a, m.globMap.ring a ∈ Set.range B.glob.α → a ∈ Set.range M.glob.α) :
    m.globMap.log.IsStrict := by
  have : QuasiCompact m.hom :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have i : Function.Injective m.globMap.ring := by
    intro a b h
    apply M.gamma.symm.injective
    apply m.hom.app_injective ⊤
    exact (glob_natural_symm m a).symm.trans
      ((congrArg B.gamma.symm h).trans (glob_natural_symm m b))
  let := m.globMap.ring.toAlgebra
  have : IsLocalization (denominators M.glob.A) B.glob.A := loc_glob sq
  refine m.globMap.log.strict_clear (i.comp (M.glob_inj im)) (B.glob_inj ib)
    B.glob_log pull (fun b => ?_)
  obtain ⟨⟨a,d⟩,e⟩ := IsLocalization.surj (denominators M.glob.A) b
  exact ⟨a,d,IsLocalization.map_units B.glob.A d,e.symm⟩

end

variable {I : Type} [SmallCategory I] (F : Frame I)

abbrev mLog (i) := (F.generic.app i).hom

lemma log_pb (i) :
    IsPullback (F.mLog i).hom (F.lb.obj i).π.hom (F.lm.obj i).π.hom gen :=
  (F.m.app i).pb

abbrev bLog (i) := (F.lb.obj i).total
abbrev modelLog (i) := (F.lm.obj i).total

lemma bLog_inj (i) : (F.bLog i).log.Injective :=
  divisorial_injective _ _

lemma modelLog_inj (i) : (F.modelLog i).log.Injective :=
  divisorial_injective _ _

lemma bLog_mem (i) (a : (F.bLog i).glob.A) :
    a ∈ Set.range (F.bLog i).glob.α ↔
      ∀ x, IsUnit ((F.bLog i).evGlob ((F.j.app i).hom x) a) :=
  (mem_divisorial_glob _ _ _).trans Set.forall_mem_range

lemma modelLog_mem (i) (a : (F.modelLog i).glob.A) :
    a ∈ Set.range (F.modelLog i).glob.α ↔
      ∀ x, IsUnit ((F.modelLog i).evGlob ((F.mLog i).hom ((F.j.app i).hom x)) a) :=
  (mem_divisorial_glob _ _ _).trans Set.forall_mem_range

lemma glob_pull (i) (a) (h : (F.mLog i).globMap.ring a ∈ Set.range (F.bLog i).glob.α) :
    a ∈ Set.range (F.modelLog i).glob.α :=
  (F.modelLog_mem i a).mpr (fun x =>
    (isUnit_map_iff ((F.mLog i).hom.mapOs _) _).mp ((F.bLog_mem i _).mp h x))

lemma pull_eq_pre {X Y : LogSch} (f : X ⟶ Y) :
    Y.chartGlob.pull f = X.chartGlob.pre f.globMap :=
  rfl

namespace Excellent

variable {F} {i} (h : F.Excellent i)
include h

lemma loc :
    letI := (F.mLog i).globMap.ring.toAlgebra
    IsLocalization (denominators (F.modelLog i).glob.A) (F.bLog i).glob.A :=
  have : IsAffine (F.modelLog i).X := h.model
  loc_glob (F.log_pb i)

lemma strict_map : (F.mLog i).globMap.log.IsStrict :=
  have : IsAffine (F.modelLog i).X := h.model
  have : IsSchemeTheoreticallyDominant (F.mLog i).hom := h.dense
  strict_glob (F.log_pb i) (F.modelLog_inj i) (F.bLog_inj i) (F.glob_pull i)

variable [DivisorFacts]

lemma strict_bar : (F.bLog i).chartGlob.IsStrict := by
  obtain ⟨l,s⟩ := h.split
  change (divisorial (F.B.obj i).X (Set.range (F.j.app i).hom)).chartGlob.IsStrict
  rw [show Set.range (F.j.app i).hom = {x | ∀ k, x ∉ (l.D k).support} from Set.ext l.range]
  exact strict_chartGlob_divisorial s.1 s.2 l.snc

lemma strict : ((F.modelLog i).chartGlob.pull (F.mLog i)).IsStrict := by
  rw [pull_eq_pre]
  exact h.strict_bar.pre h.strict_map

end Excellent

end OAI.NumberTheory.Transcendence.IntegralSearch.Frame
