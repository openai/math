module

public import OAI.NumberTheory.Transcendence.Modularity.Def.WildSlice
public import OAI.NumberTheory.Transcendence.Modularity.Def.WildExistence
public import OAI.NumberTheory.Transcendence.Modularity.Def.Spec

/-!
# Construction of the wild chart assuming the slice differential bound

Paper 6 elliptic-curve L-values consequence. See Wild plans and Probe.
We build an integral presentation over Z_p by taking a rigid trial in a
power series ring. Base change to any coefficient DVR, and apply CNL's
complete-intersection criterion to the special fiber after killing the
determinant variables.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Def.Wild

open IsLocalRing Function Filter Matrix
open Arith Arith.Local Arith.LocalCoh LocalEP


open MvPowerSeries

variable {p : Nat.Primes}

def depth (ρ : Residual p) := Module.finrank (k p) (H (ad p ρ))

abbrev DetVar (p : Nat.Primes) := Fin (tau p)
abbrev Vars (p : Nat.Primes) (ι : Type) := ι ⊕ DetVar p

abbrev Base (p : Nat.Primes) (ι : Type) [Finite ι] : RingP p :=
  (CNL.base ℤ_[p]).ps (Vars p ι)

def shift {ι : Type} [Finite ι] (ρ : Residual p) (s : ι → Spot p) (i : ι) : Base p ι :=
  (X (.inl i) : Base p ι) + ((s i).atVal ρ).val

structure Template (ρ : Residual p) (ι : Type) [Finite ι] where
  s : ι → Spot p
  spots : Transverse ρ s
  num : Nat.card ι = 6 + depth ρ
  e : CharPnt (Base p ι)
  allowed : Allowed e
  det_var (i) : param e i = X (.inr i)
  I : Ideal (Base p ι)
  x : G p → GL₂ (Base p ι)
  trial : Trial ρ s e (shift ρ s) I x
  rigid : trial.Rigid
  relations : I.spanFinrank ≤ depth ρ

lemma exists_template [Theory] (hp : p.val ≤ 5) (ρ : Residual p) (hc : Continuous ρ)
    (hd : ρ.det = cycRed p) :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (Template ρ ι) := by
  have ep := Theory.residual p hp ρ hc
  have := ep.finiteH
  have := ep.finiteZ
  obtain ⟨ι,s,fi,n,ts⟩ := exists_transverse ρ
  obtain ⟨e,he,hv⟩ := exists_allowed (A := Base p ι) (fun i => X (.inr i))
    (fun _ => CNL.X_mem _)
  have vr (i) : residue (Base p ι) (shift ρ s i) = primeRes _ ((s i).atVal ρ) := by
    rw [shift, map_add, (residue_eq_zero_iff (R := Base p ι) _).mpr (CNL.X_mem (Sum.inl i)), zero_add,
      map_natCast, ← map_natCast (primeRes _), ZMod.natCast_zmod_val]
  obtain ⟨I,x,t,r⟩ := Trial.exists_rigid (A := Base p ι) ((CNL.strict_base _).ps _)
    hc ts he.cont (fun g => by rw [he.red, ← hd]; rfl) vr
  refine ⟨ι, fi, ⟨s, ts, ?_, e, he, hv, I, x, t, r, t.span_bound r⟩⟩
  rw [n, ep.dimZ, sl_dim, Module.finrank_self, depth]

namespace Template
variable {ι : Type} [Finite ι] {ρ : Residual p} (t : Template ρ ι)

/-! At any special-fiber point where determinant variables vanish, we
have a representation with the prescribed determinant, and spot evaluations
read out the other variables. -/

abbrev fromK (A : CNL (k p)) : RingP p :=
  letI := ((algebraMap (k p) A).comp PadicInt.toZMod).toAlgebra
  CNL.of _ A

lemma point [LocalKW] (A : CNL (k p)) (f : Base p ι →+* A)
    (h : t.I ≤ RingHom.ker f) (hd : ∀ i, f (X (.inr i)) = 0)
    (gen : Dense (Algebra.adjoin (k p)
      (constants A ∪ Set.range (fun v => f (X v))) : Set A)) :
    ∃ u : GR (G p) A, Slice ρ u := by
  have tr := t.trial.push (B := fromK A) f (J := ⊥) bot_le h
  have ed : Trial.pushChar (B := fromK A) f t.e = cyclo (fromK A) := by
    apply (t.allowed.push (B := fromK A) f).unique allowed_cyclo
    intro i
    rw [param_push, t.det_var, hd, param, sub_self]
  let y := gl f ∘ t.x
  have ym (g a) : y (g*a) = y g * y a := by
    have hd' := small_iff.mp (tr.small g a)
    refine (mul_inv_eq_one.mp (Units.ext (sub_eq_zero.mp (Matrix.ext hd')))).symm
  let u : GR (G p) A := MonoidHom.mk' y ym
  refine ⟨u, tr.cont, ?_, ?_, gen.mono ?_⟩
  · have e : (residue A).comp (algebraMap (k p) A) = primeRes (fromK A) :=
      Subsingleton.elim _ _
    rw [e]
    exact MonoidHom.ext fun g => tr.red g
  · intro g
    exact congrArg Units.val ((tr.det g).trans (DFunLike.congr_fun ed g))
  · apply Algebra.adjoin_le
    rintro z (hz|⟨(i|i),rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · have e : (t.s i).atVal u = f (shift ρ t.s i) := sub_eq_zero.mp (tr.slot i)
      rw [shift, map_add, map_natCast] at e
      simp only [SetLike.mem_coe]
      rw [eq_sub_iff_add_eq.mpr e.symm]
      exact sub_mem (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)) (natCast_mem _ _)
    · simp only [SetLike.mem_coe]
      rw [hd]; exact zero_mem _

/-! ## Extending coefficients -/

open scoped CNL MvPowerSeries.WithPiTopology
def extendMap (p : Nat.Primes) (ι : Type) [Finite ι] (O : RingP p) :
    Base p ι →+* MvPowerSeries (Vars p ι) O :=
  MvPowerSeries.map (algebraMap ℤ_[p] O)

variable (O : RingP p)

def extended : Ideal (MvPowerSeries (Vars p ι) O) :=
  t.I.map (extendMap p ι O)

lemma slice_diff [LocalKW] (hs : SliceBound) (hp : p.val ≤ 5)
    (A : CNL O) (f : MvPowerSeries (Vars p ι) O →ₐ[O] A)
    (hf : Surjective f) (hk : t.extended O ≤ RingHom.ker f)
    (hd : ∀ i, f (X (.inr i)) = 0)
    (hfib : ∀ a ∈ maximalIdeal O, algebraMap O A a = 0) :
    CNL.DifferentialBound A 6 := by
  let c : ResidueField O →+* A := Ideal.Quotient.lift _ (algebraMap O A) hfib
  let := (c.comp (primeRes O)).toAlgebra
  let A' := CNL.of (k p) A
  let g := f.toRingHom.comp (extendMap p ι O)
  have gx (i) : g (X i) = f (X i) := congrArg f (MvPowerSeries.map_X ..)
  have cm (x) : c x ∈ constants A' := by
    let := (primeRes O).toAlgebra
    have : CharP (ResidueField O) p := charP_of_injective_algebraMap
      (algebraMap (k p) (ResidueField O)).injective p
    constructor
    · by_cases h : x = 0
      · exact Or.inl (by rw [h, map_zero])
      · have ho := isOfFinOrder_of_finite (Units.mk0 _ h)
        exact Or.inr (c.toMonoidHom.isOfFinOrder ((Units.coeHom _).isOfFinOrder ho))
    · obtain ⟨y,rfl⟩ := Finite.surjective_of_injective
        (frobenius (ResidueField O) p).injective x
      exact ⟨c y, (map_pow ..).symm⟩
  suffices ∃ u : GR (G p) A', Slice ρ u by
    obtain ⟨u,hu⟩ := this
    exact hs hp hu
  refine t.point A' g (fun a ha => hk (Ideal.mem_map_of_mem _ ha))
    (fun i => (gx _).trans (hd i)) ?_
  apply (CNL.dense_adjoin_image f (CNL.continuous f) hf (CNL.dense_adjoin_X _ _)).mono
  intro a ha
  change a ∈ Algebra.adjoin (k p) _
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hy
    exact Algebra.subset_adjoin (Or.inr ⟨i,gx i⟩)
  | algebraMap y => exact Algebra.subset_adjoin (Or.inl (cm (residue O y)))
  | add _ _ _ _ h j => exact add_mem h j
  | mul _ _ _ _ h j => exact mul_mem h j

lemma ci [CNL.CICriterion] [LocalKW] [IsDomain O] [IsDiscreteValuationRing O]
    (hs : SliceBound) (hp : p.val ≤ 5)
    (R : CNL O) (f : MvPowerSeries (Vars p ι) O →ₐ[O] R)
    (hf : Surjective f) (hk : RingHom.ker f = t.extended O) :
    R.AbsDomain ∧ ringKrullDim R ≤ if p.val = 2 then 8 else 9 := by
  let y : DetVar p → R := fun i => f (X (.inr i))
  have hy (i) : y i ∈ maximalIdeal R := CNL.map_mem f (CNL.X_mem _)
  let J := CNL.fiberIdeal O R ⊔ Ideal.span (Set.range y)
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top' <|
    sup_le (CNL.fiberIdeal_le O R) (Ideal.span_le.mpr (Set.range_subset_iff.mpr hy))
  let A := R.quotient J hJ
  let q : R →ₐ[O] A := Ideal.Quotient.mkₐ O J
  have diff : CNL.DifferentialBound A 6 := by
    refine t.slice_diff O hs hp A (q.comp f)
      ((Ideal.Quotient.mkₐ_surjective O J).comp hf) ?_ ?_ ?_
    · rw [← hk]
      intro a ha
      have : f a = 0 := ha
      change q (f a) = 0
      rw [this,map_zero]
    · exact fun i => Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_right (Ideal.subset_span ⟨i,rfl⟩))
    · intro a ha
      rw [← q.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
  have rank : (RingHom.ker f).spanFinrank ≤ depth ρ := by
    rw [hk]
    exact (Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)).trans t.relations
  obtain ⟨ad,dim⟩ := CNL.CICriterion.apply R 6 (depth ρ) f hf rank y hy
    (by rw [Nat.card_sum, t.num]) diff
  refine ⟨ad, ?_⟩
  rw [dim, Nat.card_fin, tau]
  split <;> norm_num

lemma proper : t.extended O ≠ ⊤ :=
  ne_top_of_le_ne_top (Ideal.IsPrime.ne_top' (I := maximalIdeal _)) <|
    Ideal.map_le_iff_le_comap.mpr (fun _ ha => CNL.map_mem _ (t.trial.proper ha))

/-- Restrict coefficient ring back to Z_p. -/
abbrev restrict (A : CNL O) : RingP p :=
  letI := ((algebraMap O A).comp (algebraMap ℤ_[p] O)).toAlgebra
  CNL.of _ A

lemma realize [LocalKW] (A : CNL O) (u : GR (G p) (restrict O A))
    (uc : Continuous u) (ur : ∀ g, Red (u g) (ρ g)) (ud : Allowed u.det) :
    ∃ f : MvPowerSeries (Vars p ι) O →ₐ[O] A, t.extended O ≤ RingHom.ker f ∧
      ∀ g, gl f.toRingHom (gl (extendMap p ι O) (t.x g)) = u g := by
  let z : Vars p ι → A :=
    Sum.elim (fun i => (t.s i).atVal u - ((t.s i).atVal ρ).val) (param u.det)
  have hz : ∀ v, z v ∈ maximalIdeal A := by
    rintro (i|i)
    · change (t.s i).atVal u - ((t.s i).atVal ρ).val ∈ maximalIdeal (restrict O A)
      rw [← residue_eq_zero_iff, map_sub, map_natCast, sub_eq_zero,
        ← map_natCast (primeRes (restrict O A)), ZMod.natCast_zmod_val]
      exact red_iff.mp (ur _) _ _
    · exact ud.param_mem i
  obtain ⟨f,-,hf⟩ := CNL.exists_evalPS (Algebra.ofId O A) z hz
  let g : Base p ι →+* restrict O A := f.toRingHom.comp (extendMap p ι O)
  have gx (i) : g (X i) = z i :=
    (congrArg f (MvPowerSeries.map_X ..)).trans (hf i)
  have he : u.det = Trial.pushChar g t.e := by
    apply ud.unique (t.allowed.push g)
    intro i
    rw [param_push, t.det_var, gx]
    rfl
  have hv (i) : (t.s i).atVal u = g (shift ρ t.s i) := by
    rw [shift, map_add, map_natCast, gx]
    exact (sub_add_cancel ..).symm
  obtain ⟨h,hx⟩ := t.trial.specializes t.rigid t.spots g u uc ur (DFunLike.congr_fun he) hv
  exact ⟨f, Ideal.map_le_iff_le_comap.mpr (fun _ ha => h ha), fun σ =>
    (Units.ext (Matrix.ext fun _ _ => rfl)).trans (hx σ)⟩

include t in
lemma result [CNL.CICriterion] [LocalKW] [IsDomain O] [IsDiscreteValuationRing O]
    (hs : SliceBound) (hp : p.val ≤ 5) :
    ∃ (R : CNL O) (M : G p → GL₂ R), R.AbsDomain ∧
      ringKrullDim R ≤ (if p.val = 2 then 8 else 9) ∧
      ∀ (A : CNL O) (u : GR (G p) (restrict O A)), Continuous u →
        (∀ g, Red (u g) (ρ g)) → Allowed u.det →
        ∃ f : R →ₐ[O] A, ∀ g, gl f.toRingHom (M g) = u g := by
  let R := ((CNL.base O).ps (Vars p ι)).quotient (t.extended O) (t.proper O)
  let q : MvPowerSeries (Vars p ι) O →ₐ[O] R := Ideal.Quotient.mkₐ O _
  obtain ⟨ad,dim⟩ := t.ci O hs hp R q (Ideal.Quotient.mkₐ_surjective O _)
    (Ideal.mk_ker ..)
  refine ⟨R, gl q.toRingHom ∘ gl (extendMap p ι O) ∘ t.x, ad, dim, ?_⟩
  intro A u uc ur ud
  obtain ⟨f,h,hx⟩ := t.realize O A u uc ur ud
  exact ⟨Ideal.Quotient.liftₐ _ f (fun _ ha => h ha),
    fun g => (Units.ext (Matrix.ext fun _ _ => rfl)).trans (hx g)⟩

end Template

lemma assemblyStepWild [Theory] [CNL.CICriterion] [LocalKW] (hs : SliceBound) :
    WildBound := by
  intro p r hr
  have hd : (r.loc p).det = cycRed p := by
    apply MonoidHom.ext
    intro g
    rw [GR.det_loc, hr.det_cyc, cycMod, MonoidHom.comp_apply, cycQ_loc]
    rfl
  obtain ⟨ι, _, ⟨t⟩⟩ := exists_template hr.small (r.loc p) (GR.continuous_loc hr.continuous p) hd
  filter_upwards [largeCoeff_fd p] with F hF
  let O := CNL.of ℤ_[p] (integers F)
  have : IsDomain O := inferInstanceAs (IsDomain (integers F))
  have : IsDiscreteValuationRing O :=
    inferInstanceAs (IsDiscreteValuationRing (integers F))
  obtain ⟨R,M,ad,dim,h⟩ := t.result O hs hr.small
  refine ⟨⟨R,ad,M⟩, dim, ?_⟩
  intro A ha u uc ur' ud
  have ur (g) : Red (A := Template.restrict O A) (u g) (r.loc p g) := by
    have e : primeRes (Template.restrict O A) =
        (algebraMap (res F) (ResidueField A)).comp (algebraMap _ _) :=
      Subsingleton.elim _ _
    apply red_iff.mpr
    intro i j
    rw [e, RingHom.comp_apply]
    refine (ha.residue_aug _).symm.trans ?_
    exact congrArg _ (congrArg (fun y : GR (G p) (res F) => y g i j) ur')
  exact h A u uc ur (det_allowed _ uc ur hd ud)

end OAI.NumberTheory.Transcendence.Modularity.Def.Wild
