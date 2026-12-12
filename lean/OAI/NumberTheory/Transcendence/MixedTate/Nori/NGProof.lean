module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.NG
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import OAI.NumberTheory.Transcendence.MixedTate.AV.NFProof
import OAI.NumberTheory.Transcendence.Geo.Spread.CellExamples
import OAI.NumberTheory.Transcendence.MumfordTate.G.Lift
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ResReader
import OAI.NumberTheory.Transcendence.MixedTate.Nori.ArithmeticProof
import OAI.NumberTheory.Transcendence.Groups.RSys.Weaken
import OAI.NumberTheory.Transcendence.Groups.RSys.FullRestrict
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
# Nori realizations and descent

The descent key is that over each number field, to read the Nori
category it suffices to read the gauges restricted from qbar and
the comparison jumps (`full_on`). This comes from gauge
factorization over ℚ and the action on Artin motives.

Use restriction of scalars to get motives over qbar as subquotients
of motives base changed from ℚ. After descending the *de Rham data*
of the subquotient situation to a number field, the key property
gives an actual motive there.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.NG
open Groups MumfordTate Deep

variable {K L E : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

private abbrev res (h : K ≤ L) : Gauge (embed L) →* Gauge (embed K) :=
  Gauge.res (incl h) rfl

private lemma base_base (h : K ≤ L) (h' : L ≤ E) (X : System K n) :
    base h' (base h X) = base (h.trans h') X := by
  refine RSys.ext rfl (funext fun g => ?_)
  change X.T (res h (res h' g)) = X.T (res (h.trans h') g)
  congr 1
  refine Gauge.res_res _ _ _ ?_ g
  rw [← Sp.map_comp]
  rfl

private abbrev resRat (K : IntermediateField ℚ ℂ) : Gauge (embed K) →* Gauge ratInC :=
  Gauge.res (algebraMap ℚ K) (Subsingleton.elim ..)

private lemma resRat_res (h : K ≤ L) (g : Gauge (embed L)) :
    resRat K (res h g) = resRat L g :=
  Gauge.res_res _ _ _ (Subsingleton.elim ..) _

private abbrev baseRat (K : IntermediateField ℚ ℂ) (X : ASys ratInC ⊥ n) : System K n :=
  X.restrict K (resRat K)

private lemma base_baseRat (h : K ≤ L) (X : ASys ratInC ⊥ n) :
    base h (baseRat K X) = baseRat L X :=
  RSys.ext rfl (funext fun g => congrArg X.T (resRat_res h g))


section descent

variable [ArchTheory]

private lemma resRat_injective (hk : K ≤ qbar) :
    Function.Injective (resRat K) :=
  have : Algebra.IsAlgebraic ℚ K := (le_algebraicClosure_iff ..).mp hk
  Gauge.res_injective _ (Gauge.quotients_rat (embed K))

private lemma base_refl (hk : K ≤ qbar) (X : System K n) :
    base le_rfl X = X :=
  RSys.ext rfl (funext fun g => congrArg X.T
    (resRat_injective hk (resRat_res le_rfl g)))

section NF

variable [NumberField K]

private lemma fixes (g : Gauge (embed K)) (σ : GalC)
    (e : resRat K g = jumpGauge ratInC σ) : Fixes σ K := by
  classical
  intro x
  let s := σ.symm.toRingHom.comp (embed K)
  have he : σ.toRingHom.comp s = embed K :=
    RingHom.ext (fun y => σ.apply_symm_apply ((embed K) y))
  have h := jumpArtin K σ (fun t => t x) s
  rw [he, ← e] at h
  have hx := (Gauge.artinAct_res_nf (embed K) g (fun t => t x)).symm.trans h
  exact (congrArg σ hx).trans (σ.apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
private lemma factor [ArithmeticFactor] (g : Gauge (embed K)) :
    ∃ (σ : GalC) (_ : Fixes σ K) (h : Gauge (embed qbar)),
      g = jumpGauge (embed K) σ * res (nf_le_qbar K) h := by
  obtain ⟨σ,h,e⟩ := ArithmeticFactor.factor (resRat K g)
  have hk := nf_le_qbar K
  have hf : Fixes σ K := by
    apply fixes (g * (res hk h)⁻¹)
    rw [map_mul, e, map_inv, resRat_res]
    exact mul_inv_cancel_right _ _
  refine ⟨σ,hf,h,resRat_injective hk ?_⟩
  rw [map_mul, resRat_res]
  have hr : resRat K (jumpGauge (embed K) σ) = jumpGauge ratInC σ :=
    res_jumpGauge .val _ hf
  rw [hr]
  exact e

variable [ArithmeticFactor] [ArithmeticData]

private lemma full_on {X : System K n} (hX : N K X) :
    X.FullOn (res (nf_le_qbar K)) := by
  let r := res (nf_le_qbar K)
  rw [RSys.fullOn_iff]
  intro g
  obtain ⟨σ,hf,h,rfl⟩ := factor g
  rw [IsArNori.T_mul hX, IsArNori.T_jumpGauge hX .val hf]
  exact mul_mem ((X.restrict K r).jump_mem_group hf)
    ((X.restrict K r).T_mem_group h)

end NF

variable [ArithmeticData]

private lemma generated :
    N qbar ≤ (IsArNori ratInC ⊥).Weaken qbar (resRat qbar) := by
  refine RSys.Pred.generate_le ?_ ((tensorClosed_isArNori ..).weaken ..)
  rintro _ _ _ _ ⟨X,i,r,rfl⟩
  obtain ⟨Y,f,hf⟩ := Cell.ForgetToQ.exists_surj X
  let t := Y.frames ratInC i
  exact ⟨.of _,_,t.isArNori_aSys ⊥,.of_epi
    (t.isHom_bc_aSys .val (Subsingleton.elim ..) f r)
    ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr (hf _ _ _ _))⟩

variable [ArithmeticFactor]

private lemma descended (X : System qbar n) (hX : N qbar X) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (Y : System K n), N K Y ∧ down Y = X := by
  obtain ⟨m,Z,hZ,h⟩ := generated _ _ _ _ hX
  obtain ⟨K,hk,le,h⟩ := h.descend le_rfl
  have hZk : N K (baseRat K Z) := IsArNori.bc hZ .val _ bot_le
  change (X.restrict K id).Subquotient ((baseRat qbar Z).restrict K id) at h
  rw [← base_baseRat le] at h
  obtain ⟨Y,e,h⟩ := (full_on hZk).lift_subquotient h
  exact ⟨K,hk,Y,.subquotient hZk h,congrArg (·.restrict qbar id) e⟩

omit [DecidableEq n] [DecidableEq m] [ArchTheory] [ArithmeticData] [ArithmeticFactor] in
private lemma finite_field (K : IntermediateField ℚ ℂ) [NumberField K]
    (x : Matrix m n ℂ) (hx : IsRationalPoint qbar x) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧ IsRationalPoint L x := by
  have hd : DefinedOver qbar {x} := definedOver_singleton_iff.mpr hx
  obtain ⟨E,_,he⟩ := zClosed_singleton.definedOver_finite ℚ hd
  let L := E.map qbar.val
  have : FiniteDimensional ℚ L :=
    .of_surjective _ (E.equivMap qbar.val).toLinearEquiv.surjective
  have : IsRationalPoint L x := fun σ h =>
    definedOver_singleton_iff.mp he σ (fun y => h ⟨_,y,y.prop,rfl⟩)
  exact ⟨K ⊔ L, NumberField.of_module_finite ℚ _, le_sup_left,
    this.weaken le_sup_right⟩

private lemma hom [NumberField K]
    (X : System K n) (Y : System K m) (hX : N K X) (hY : N K Y) (f : Matrix m n ℂ)
    (hf : (down X).IsHom (down Y) f) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      (base h X).IsHom (base h Y) f := by
  obtain ⟨L,hl,h,hf'⟩ := finite_field K (X.dR Y f) hf.rat_dR
  have hx : N L (base h X) := IsArNori.bc hX .val _ h
  have hy : N L (base h Y) := IsArNori.bc hY .val _ h
  refine ⟨L,hl,h,(full_on (.sum hx hy)).isHom_iff.mpr ⟨hf.rat,hf',?_⟩⟩
  have : (down (base h X)).IsHom (down (base h Y)) f := by
    rw [down,down,base_base,base_base]
    exact hf
  exact this.comm

end descent

open Spread

private def PairOver {S T : Scheme.{0}} (f : T ⟶ S) {A B : SFT T} (b : B ⟶ A) : Prop :=
  ∃ (X Y : SFT S) (y : Y ⟶ X) (c : SFT.Cart f B Y) (d : SFT.Cart f A X),
    IsClosedImmersion y.hom ∧ c.Comm d b y

private lemma pair_spread [BasicFacts.{0}]
    {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (S : Tower (WithTop I)) [S.Good] {A B : SFT (S.obj ⊤)}
    (b : B ⟶ A) (ha : IsFP A.π) (hb : IsFP B.π)
    (h : IsClosedImmersion b.hom) :
    ∃ k : I, PairOver (S.map (i := k) le_top) b := by
  obtain ⟨i,⟨U,⟨u⟩⟩,V,⟨v⟩⟩ := ((spread_obj S A ha).and (spread_obj S B hb)).exists
  obtain ⟨j,hij,w,hw⟩ := (v.spread_hom u b).exists
  obtain ⟨k,hjk,h⟩ := (hw.spread (@IsClosedImmersion) h).from_scope.exists
  exact ⟨k,_,_,_,_,_,h ⊥,hw.comm (le_top (a := Scope.of k hjk))⟩

private lemma pair [BasicFacts.{0}] {A B : SchFT qbar}
    (b : B ⟶ A) [IsClosedImmersion b.hom] :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (X Y : SchFT K) (y : Y ⟶ X)
      (c : SFT.Cart (Sp.map (incl (nf_le_qbar K))) B Y)
      (d : SFT.Cart (Sp.map (incl (nf_le_qbar K))) A X),
        IsClosedImmersion y.hom ∧ c.Comm d b y := by
  obtain ⟨k,h⟩ := pair_spread ComplexNF.tower b (sft_fp A) (sft_fp B) ‹IsClosedImmersion b.hom›
  exact ⟨k.field,k.nf,h⟩

private lemma descent [BasicFacts.{0}] [ArchTheory] [ArithmeticData] [ArithmeticFactor] :
    Descent where
  refl hk _ _ _ := base_refl hk
  trans h g _ _ _ := base_base h g
  injective {K} _ _ _ _ _ _ hX hY e :=
    (full_on (.sum hX hY)).restrict_inj (congrArg (·.restrict K id) e)
  descent := descended
  morphism := hom
  directed K L _ _ :=
    ⟨K ⊔ L, NumberField.of_module_finite ℚ _, le_sup_left, le_sup_right⟩
  pair := pair

private lemma realization [SysTheory] (pp : PP) [pp.Spec] :
    Realization pp where
  geometric h _ _ _ _ hX := by
    apply hX.restrict le_rfl
    rintro _ _ _ _ ⟨_,_,r,rfl⟩
    erw [(sysRule_natural pp h).restrict_aSys .val]
    exact r.sys_geometric pp h .val
  compatible {K L} h hL _ _ _ X := by
    refine RSys.ext rfl (funext fun a => congrArg X.T ?_)
    have e := (sysRule_natural pp hL).res_reader .val
      (show (embed L).comp (incl h) = embed K from rfl) (.inl a)
    cases a <;> exact e
  cells h _ _ _ _ _ := (sysRule_natural pp h).restrict_aSys .val
  tate h := by
    rw [← gm_dual (embed _) _, ← gm_dual_sys pp h (LandsIn.val)]
    exact congrArg RSys.dual ((sysRule_natural pp h).restrict_aSys .val _)
  hodge _ := rfl

public theorem Theorem.assemblyStep
    [BasicFacts.{0}] [SysTheory] [ArithmeticData] [ArithmeticFactor] :
    Theorem :=
  ⟨NG.descent,NG.realization⟩

end OAI.NumberTheory.Transcendence.MixedTate.NG
