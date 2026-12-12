module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Relative
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.LocalSystem
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.MixedTate.DA.GeomPoints
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgFamily

/-! # Relative frames in de Rham cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement

open AlgebraicGeometry CategoryTheory Function Module Filter
open scoped Topology

open MumfordTate.H.CI MumfordTate.H.IVHS Infinitesimal

variable {n : Deg} {s t : n.Space}

/-! ## Window checks -/

section

open Infinitesimal.Window

variable [LocalKit]

lemma windows [Geometry] (hs : n.Good s) (U) (hU : U ∈ 𝓝 s) :
    ∃ V ∈ 𝓝 s, V ⊆ U ∧ Window n V := by
  obtain ⟨W,m,l⟩ := cofinal hs U hU
  refine ⟨_,m,l,fun _ _ _ _ h => bij _ h _ _, ?_⟩
  intro s t hs ht x y
  dsimp only
  let T := between n.inter W hs ht
  rw [← parallel W hs ht x, ← parallel W hs ht y]
  exact ⟨(T.pair ..).symm, by rw [← T.hyper]; exact T.e.injective.eq_iff.symm,
    (T.primitive _).symm⟩

open scoped Infinitesimal.Cone

lemma coherent (hs : n.Good s) {i : ℤ} (hi : 2 ≤ i) :
    let H := (Cone.O (n.eqn s)).H i
    FiniteDimensional ℂ H ∧ finrank ℂ H = if i=2 then n.p else 0 := by
  dsimp only
  split
  next h =>
    subst i
    let e := Cone.dualO _ hs
    exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective, by
      rw [e.finrank_eq, Subspace.dual_finrank_eq, finrank_can]⟩
  next h =>
    have : Subsingleton ((Cone.O (n.eqn s)).H i) :=
      (CICohom.cohom (by exact Nat.zero_lt_succ 1) hs).vanish 0 (by omega) h
    exact ⟨inferInstance, finrank_zero_of_subsingleton⟩

theorem WindowChecks.of_hypotheses [Geometry] : WindowChecks where
  windows _ _ := Supplement.windows
  genus _ _ hs := by
    have := coherent hs le_rfl
    rw [ite_eq_left rfl] at this
    exact this

/-! ## Fiber dimensions -/

open DiffSpace
attribute [local irreducible] derived derivedF

lemma fiber (hs : n.Good s) :
    BaseHodge Line.φ period (n.X s) :=
  Line.base _ hs.smooth inferInstance

lemma compare_bijective (hs : n.Good s) (i : ℤ) : Bijective (compare (n.X s) i) :=
  (Cell.singleB idC ℂ i (n.X s)).bijective.comp ((fiber hs).bijective i)

lemma compare_mem (hs : n.Good s) (x) :
    compare (n.X s) 2 x ∈ filOne (n.X s) ↔ x ∈ Set.range (inc 1 _ 2) := by
  rw [filOne, ← imageF, ← (fiber hs).mem]
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  rwa [← show y = period (n.X s) 2 x from (Cell.singleB idC ℂ 2 (n.X s)).injective e]

lemma full_dims (hs : n.Good s) (ht : n.Good t) (i : ℤ) :
    finrank ℂ (Full (n.X s) i) = finrank ℂ (Full (n.X t) i) := by
  let g := {s | n.Good s}
  have : PreconnectedSpace g := isPreconnected_iff_preconnectedSpace.mp
    (n.eqn.toHomeomorph.isPreconnected_preimage.mpr (FamilySpec.isPreconnected _))
  let e (s : g) := LinearEquiv.ofBijective _ (compare_bijective s.prop i)
  have l : IsLocallyConstant (fun u : g => finrank ℂ (Full (n.X u.val) i)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    obtain ⟨W,m,-⟩ := cofinal u.prop _ Filter.univ_mem
    filter_upwards [continuous_subtype_val.continuousAt (x := u) m] with v hv
    rw [(e v).finrank_eq,(e u).finrank_eq]
    exact ((W.between hv (mem_of_mem_nhds m : u.val ∈ V W)).map ℂ i).finrank_eq

  exact l.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨t,ht⟩

lemma cut_codim (hs : n.Good s) {i : ℤ} (hi : 2 ≤ i) :
    finrank ℂ (Full (n.X s) i) =
      finrank ℂ (Cut 1 (n.X s) i) + if i=2 then n.p else 0 := by
  let Y := n.X s
  let e := LinearEquiv.ofBijective _ ((fiber hs).bijective i)
  have f0 : Line.φ Y i 0 = ⊤ := Cell.F_eq_top _ _ _ le_rfl
  let f := Line.edge Y hs.smooth inferInstance 0 i
  let eq : Line.φ Y i 0 ≃ₗ[ℂ] _ :=
    (LinearEquiv.ofEq _ _ f0).trans (Submodule.topEquiv)
  let a := f.comp eq.symm.toLinearMap
  have surj : LinearMap.range a = ⊤ := LinearMap.range_eq_top.mpr
    ((Line.surjective_edge Y hs.smooth inferInstance 0 i).comp eq.symm.surjective)
  have ker : LinearMap.ker a = Line.φ Y i 1 :=
    SetLike.ext fun x => Line.edge_zero Y hs.smooth inferInstance 0 i (eq.symm x)
  have c (k : ℤ) := (Patch.onH (Torelli.exteriorBasis _ 0).symm k).trans
    (Patch.onH (Torelli.ΩForm (n.eqn s)).exteriorZero k)
  rw [e.finrank_eq, ← a.finrank_range_add_finrank_ker, ker, surj, finrank_top,
    (Line.cutEq Y hs.smooth inferInstance 1 i).finrank_eq, add_comm]
  rw [sub_zero]
  exact congrArg (_ + ·) ((c i).finrank_eq.trans (coherent hs hi).2)

end

/-! ## Module lemma

Constant complex fiber dimensions (including the generic point).
We want local bases, with control over the vectors chosen. -/

section

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {ι : Type} {z : ι → V} {r : R}

abbrev SpansAfter (z : ι → V) (r : R) : Prop :=
  ∀ x : V, r • x ∈ Submodule.span R (Set.range z)

open TensorProduct

private lemma annihilator_via_dual [Module.Finite R V] (σ : R →+* ℂ)
    (h : ∀ f : V →ₛₗ[σ] ℂ, f = 0) :
    ∃ r, σ r ≠ 0 ∧ ∀ x : V, r • x = 0 := by
  let p : PrimeSpectrum R := ⟨RingHom.ker σ, RingHom.ker_isPrime σ⟩
  suffices p ∉ Module.support R V by
    obtain ⟨r,hr,hp⟩ := SetLike.not_le_iff_exists.mp
      (mt Module.mem_support_iff_of_finite.mpr this)
    exact ⟨r,hp,Module.mem_annihilator.mp hr⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let K := p.asIdeal.ResidueField
  let e : K →+* ℂ := Ideal.ResidueField.lift p.asIdeal σ le_rfl
    (fun _ h => isUnit_iff_ne_zero.mpr h)
  have comm (a : R) : e (algebraMap R K a) = σ a := Ideal.ResidueField.lift_algebraMap ..
  let b := Module.Free.chooseBasis K (K ⊗[R] V)
  have zero (x : V) : (1 : K) ⊗ₜ[R] x = 0 := by
    apply b.repr.injective; ext i
    rw [map_zero, Finsupp.zero_apply]
    apply_fun e
    · let l := ((b.coord i).restrictScalars R).comp (TensorProduct.mk R K V 1)
      let a : V →ₛₗ[σ] ℂ :=
        { toFun := fun y => e (l y)
          map_add' := by intros; simp
          map_smul' := by intro r y; rw [map_smul, Algebra.smul_def, map_mul, comm]; rfl }
      rw [map_zero]
      exact LinearMap.congr_fun (h a) x
    · exact e.injective
  rw [mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  apply subsingleton_of_forall_eq 0
  intro x
  induction x with
  | add _ _ a b => rw [a,b,add_zero]
  | tmul a x =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', zero, smul_zero]

lemma spans_after {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite R V]
    {σ : R →+* ℂ} {f : V → W} (bc : IsBC σ f)
    (span : Submodule.span ℂ (Set.range (f ∘ z)) = ⊤) :
    ∃ r, σ r ≠ 0 ∧ SpansAfter z r := by
  let S := Submodule.span R (Set.range z)
  have h (l : V ⧸ S →ₛₗ[σ] ℂ) : l = 0 := by
    let a := l.comp S.mkQ
    have van : ⊤ ≤ LinearMap.ker (bc.lift a) := by
      rw [← span, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      have : S.mkQ (z i) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i,rfl⟩)
      exact (bc.lift_apply a _).trans ((congrArg l this).trans (map_zero _))
    ext x
    exact (bc.lift_apply a x).symm.trans (van trivial)
  obtain ⟨r,hr,v⟩ := annihilator_via_dual σ h
  exact ⟨r,hr, fun x => (Submodule.Quotient.mk_eq_zero S).mp (v (S.mkQ x))⟩

variable {S W : Type} [CommRing S] [AddCommGroup W] [Module S W]

lemma SpansAfter.base (h : SpansAfter z r) {τ : R →+* S} {f : V → W}
    (bc : IsBC τ f) (hr : IsUnit (τ r)) :
    Submodule.span S (Set.range (f ∘ z)) = ⊤ := by
  let T := Submodule.span S (Set.range (f ∘ z))
  let := τ.toAlgebra
  have forward : ∀ v ∈ Submodule.span R (Set.range z), f v ∈ T := by
    intro v hv
    change bc.linearMap v ∈ T
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ _ _ h k => rw [map_add]; exact T.add_mem h k
    | smul _ _ _ h => rw [LinearMap.map_smulₛₗ]; exact T.smul_mem _ h
  apply top_unique
  rw [← bc.span_range, Submodule.span_le]
  rintro _ ⟨v,rfl⟩
  have a := forward _ (h v)
  rw [bc.map_smul] at a
  exact (T.smul_mem_iff_of_isUnit hr).mp a

variable [Fintype ι]

structure After (z : ι → V) (r : R) : Prop where
  span : SpansAfter z r
  li : LinearIndependent R z

lemma After.base (h : After z r) {τ : R →+* S} {f : V → W}
    (bc : IsBC τ f) (u : IsUnit (τ r)) : ∃ b : Basis ι S W, ∀ i, f (z i) = b i := by
  classical
  suffices li : LinearIndependent S (f ∘ z) from
    ⟨Basis.mk li (h.span.base bc u).ge, fun i => by simp⟩
  let b := Basis.span h.li
  let l := ((r • LinearMap.id).codRestrict _ h.span)
  have eq (i) : l (z i) = r • b i := Subtype.ext (by simp [l,b])
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  let a : V →ₛₗ[τ] S := τ.toSemilinearMap.comp ((b.coord i).comp l)
  have c := congrArg (bc.lift a) hg
  simp only [Function.comp_apply, map_sum, map_smul, bc.lift_apply, map_zero] at c
  change ∑ j, g j * τ (b.repr (l (z j)) i) = 0 at c
  simpa [eq, apply_ite τ, Finsupp.single_apply, u.mul_left_eq_zero] using c

variable [Algebra ℚ R] [Algebra.FiniteType ℚ R]

lemma realize (p : Ideal R) [p.IsPrime] : ∃ σ : R →+* ℂ, RingHom.ker σ = p := by
  have : LocallyOfFiniteType (Sp.map (algebraMap ℚ R)) :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨a,h⟩ := (Sp.map (algebraMap ℚ R)).complex_point ⟨p,inferInstance⟩
  exact ⟨a.toRingHom, by rw [← Sp.support_asIdeal_field,h]⟩

variable (R V) in
def Constant : Prop :=
  ∀ ⦃A B : Type⦄ [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {σ τ : R →+* ℂ} {f : V → A} {g : V → B},
    IsBC σ f → IsBC τ g → finrank ℂ A = finrank ℂ B

variable [IsDomain R] [Module.Finite R V]

lemma Constant.after (h : Constant R V)
    {A : Type} [AddCommGroup A] [Module ℂ A]
    {σ : R →+* ℂ} {f : V → A} (bc : IsBC σ f)
    (span : Submodule.span ℂ (Set.range (f ∘ z)) = ⊤)
    (rank : Fintype.card ι = finrank ℂ A) :
    ∃ r, σ r ≠ 0 ∧ After z r := by
  obtain ⟨r,hr,s⟩ := spans_after bc span
  refine ⟨r,hr,s,?_⟩
  obtain ⟨τ,e⟩ := realize (⊥ : Ideal R)
  have inj := (RingHom.injective_iff_ker_eq_bot τ).mpr e
  let := τ.toAlgebra
  let g := TensorProduct.mk R ℂ V 1
  have b : IsBC τ g := (TensorProduct.isBaseChange R V ℂ).isBC
  have u : IsUnit (τ r) := isUnit_iff_ne_zero.mpr (by
    rw [Ne, map_eq_zero_iff _ inj]; rintro rfl; exact hr (map_zero _))
  have li : LinearIndependent ℂ (g ∘ z) := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,s.base b u,finrank_top,
      ← h bc b,rank]
  refine Fintype.linearIndependent_iff.mpr fun a eq i => inj ?_
  rw [map_zero]
  refine Fintype.linearIndependent_iff.mp li (τ ∘ a) ?_ i
  simp only [Function.comp_apply, ← b.map_smul, ← map_sum, eq, map_zero]

lemma lifts {A U : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    {f : U → A} (h : Submodule.span ℂ (Set.range f) = ⊤)
    {k : ℕ} (e : finrank ℂ A = k) :
    ∃ z : Fin k → U, Submodule.span ℂ (Set.range (f ∘ z)) = ⊤ := by
  obtain ⟨s,hs,g,li⟩ := exists_linearIndependent ℂ (Set.range f)
  rw [h, ← Subtype.range_coe (s := s)] at g
  let b := Basis.mk li g.ge
  have := li.finite
  let := Fintype.ofFinite s
  let i := (Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans e)).symm
  choose z hz using fun j => hs (i j).property
  exact ⟨z, by rw [show f ∘ z = Subtype.val ∘ i from funext hz, i.surjective.range_comp, g]⟩

lemma Constant.flat (h : Constant R V) : Module.Flat R V := by
  refine Module.flat_of_localized_maximal V fun p _ => ?_
  obtain ⟨σ,e⟩ := realize p
  let := σ.toAlgebra
  have bc := (TensorProduct.isBaseChange R V ℂ).isBC
  obtain ⟨z,s⟩ := lifts bc.span_range rfl
  obtain ⟨r,hr,a⟩ := h.after bc s (Fintype.card_fin _)
  have rp : r ∈ p.primeCompl := (show r ∉ p by rw [← e]; exact hr)
  obtain ⟨b,-⟩ := a.base (LocalizedModule.isBaseChange p.primeCompl V).isBC
    (IsLocalization.map_units _ (⟨r,rp⟩ : p.primeCompl))
  have := Module.Free.of_basis b
  exact Module.Flat.trans R (Localization p.primeCompl) _

end

/-! ## Base change -/

open LogFam DiffSpace

variable [LocalKit]
variable {R : Type} [CommRing R] {f : Eqns n.fmt R} {T : Theory}

attribute [local irreducible] derived derivedF
  LogFam.space LogFam.Map.space LogFam.spaceScalar Scheme.Hom.spSections

def BC (T : Theory) (X : SchFT R) (i : ℤ) : Prop :=
  ∀ ⦃S : Type⦄ [CommRing S] {σ : R →+* S} {Y : SchFT S}
    (c : SFT.Cart (Sp.map σ) Y X), IsBC σ (M.sp T c i)

lemma bc {X : SchFT R} (sm : Smooth X.π) (t : IsDR T)
    {i} (h : ∀ j, i < j → Module.Flat R (M T X j)) : BC T X i := by
  intro S _ σ Y c
  have fl : (lg X).FlatFamily :=
    ⟨inferInstanceAs (AlgebraicGeometry.Flat X.π),
      (lg X).vb_of_strict (LogSch.unitsMap_strict _) sm⟩
  let := T.scalar ((lg X).spaceScalar (LogSch.spScalars R))
  let := T.scalar ((lg Y).spaceScalar (LogSch.spScalars S))
  have rbc : (T.map (lgMap c).space).RBC σ :=
    by
      let r : (LogSch.units (Sp R)).X ⟶ Sp R := 𝟙 (Sp R)
      let s : (LogSch.units (Sp S)).X ⟶ Sp S := 𝟙 (Sp S)
      have : IsIso r := IsIso.id (Sp R)
      have : IsIso s := IsIso.id (Sp S)
      have m := EvalFacts.vertex_rbc (S := LogSch.units (Sp S)) (T := LogSch.units (Sp R))
        (f := lgMap c) t σ r s fl.admissible (inferInstanceAs (IsSFT X.π))
        (lgMap_bc c) ((Category.comp_id _).trans (Category.id_comp _).symm) (Or.inr fl)
      exact m
  exact rbc.isBC i (Or.inr h)

attribute [local irreducible] M.sp inc

abbrev Both (T : Theory) := T = derived ∨ T = derivedF 1

omit [LocalKit] in
lemma Both.dr (h : Both T) : IsDR T := by
  rcases h with rfl|rfl
  · exact .all
  · exact .cut 1

lemma constant (good : f.Good) (t : Both T)
    {i : ℤ} (hi : 2 ≤ i) (b : BC T f.scheme i) :
    Constant R (M T f.scheme i) := by
  intro A B _ _ _ _ σ τ u v hu hv
  obtain ⟨p,hp⟩ := n.eqn.surjective (f.map σ)
  obtain ⟨q,hq⟩ := n.eqn.surjective (f.map τ)
  have a : n.Good p := by unfold Deg.Good; rw [hp]; exact good.map σ
  have c : n.Good q := by unfold Deg.Good; rw [hq]; exact good.map τ
  rw [(hu.liftEquiv (b (f.cart _ hp.symm))).finrank_eq,
      (hv.liftEquiv (b (f.cart _ hq.symm))).finrank_eq]
  have g := full_dims a c i
  rcases t with rfl|rfl
  · exact g
  rw [cut_codim a hi, cut_codim c hi] at g
  exact add_right_cancel g

lemma finite [IsNoetherianRing R] (f : Eqns n.fmt R) (t : Both T) (i) :
    Module.Finite R (M T f.scheme i) :=
  (EvalFacts.ofSFT_finite t.dr _ inferInstance).finite i

section

variable [Algebra ℚ R] [Algebra.FiniteType ℚ R] [IsDomain R]

lemma base_change (good : f.Good) (t : Both T) : BC T f.scheme 2 := by
  have := Algebra.FiniteType.isNoetherianRing ℚ R
  obtain ⟨m,hm⟩ := (EvalFacts.ofSFT_finite t.dr f.scheme inferInstance).above
  have fl (i : ℤ) (hi : 2 ≤ i) : Module.Flat R (M T f.scheme i) := by
    induction i using WellFounded.induction (measure fun j => (m + 1 - j).toNat).wf with
    | h i ih =>
      by_cases e : m < i
      · have : Subsingleton (M T f.scheme i) := hm i e
        infer_instance
      have := finite f t i
      refine (constant good t hi (bc good.smooth t.dr ?_)).flat
      intro j hj
      exact ih _ (show (m+1-j).toNat < (m+1-i).toNat by omega) (by omega)
  exact bc good.smooth t.dr fun j h => fl j h.le

omit [LocalKit] in private lemma bd : Both derived := Or.inl rfl
omit [LocalKit] in private lemma bf : Both (derivedF 1) := Or.inr rfl

attribute [local irreducible] M

lemma adapted (good : f.Good) (hs : n.Good s) (σ : R →+* ℂ)
    (c : SFT.Cart (Sp.map σ) (n.X s) f.scheme) :
    ∃ r, σ r ≠ 0 ∧
      ∀ {S : Type} [CommRing S] (τ : R →+* S) (_ : IsUnit (τ r)) {Y : SchFT S}
        (_ : SFT.Cart (Sp.map τ) Y f.scheme), ∃ k, Nonempty (Adapted Y k n.p) := by
  have := Algebra.FiniteType.isNoetherianRing ℚ R
  have := finite f bd 2
  have := finite f bf 2
  have : FiniteDimensional ℂ (Full (n.X s) 2) := finite _ bd 2
  have : FiniteDimensional ℂ (Cut 1 (n.X s) 2) := finite _ bf 2
  have d := base_change good bd
  have g := base_change good bf
  have dim := cut_codim hs le_rfl
  rw [ite_eq_left rfl] at dim
  obtain ⟨z,hz⟩ := lifts (g c).span_range rfl
  let p := inc 1 (n.X s) 2
  let U := LinearMap.range p
  have qdim : finrank ℂ (Full (n.X s) 2 ⧸ U) = n.p := by
    have h : finrank ℂ U = _ :=
      (LinearEquiv.ofInjective p ((fiber hs).strict 1 2)).finrank_eq.symm
    have := U.finrank_quotient_add_finrank
    rw [dim,h,add_comm] at this
    exact add_left_cancel this
  obtain ⟨v,hv⟩ := lifts (f := U.mkQ ∘ Full.sp c 2)
    (by rw [Set.range_comp, ← Submodule.map_span,(d c).span_range,U.map_mkQ_eq_top,sup_top_eq]) qdim
  let w := Sum.elim (inc 1 _ 2 ∘ z) v
  have hw : Submodule.span ℂ (Set.range (Full.sp c 2 ∘ w)) = ⊤ := by
    have e : Full.sp c 2 ∘ w = Sum.elim (p ∘ (Cut.sp 1 c 2 ∘ z)) (Full.sp c 2 ∘ v) :=
      funext fun | .inl _ => (inc_sp ..).symm | .inr _ => rfl
    rw [e, Set.Sum.elim_range, Submodule.span_union, Set.range_comp,
      ← Submodule.map_span, hz, Submodule.map_top]
    rw [← U.map_mkQ_eq_top,Submodule.map_span, ← Set.range_comp]
    exact hv
  obtain ⟨r,hr,a⟩ := (constant good bd le_rfl d).after (d c) hw (by simpa using dim.symm)
  obtain ⟨r',hr',b⟩ := (constant good bf le_rfl g).after (g c) hz (Fintype.card_fin _)
  refine ⟨r*r',by rw [map_mul]; exact mul_ne_zero hr hr', ?_⟩
  intro S _ τ hn Y j
  rw [map_mul,IsUnit.mul_iff] at hn
  obtain ⟨u,hu⟩ := a.base (d j) hn.1
  obtain ⟨u',hu'⟩ := b.base (g j) hn.2
  refine ⟨_, ⟨u,u',fun i => ?_⟩⟩
  rw [← hu', ← hu]
  exact inc_sp ..

end

/-! ## Principal opens -/

open MvPolynomial

variable {D : ParamRing n}

section
omit [LocalKit]

abbrev ev (s : n.Space) := eval₂Hom (algebraMap ℚ ℂ) s.ofLp

lemma openD (D : ParamRing n) : IsOpen (n.onOpen D) := by
  suffices Continuous fun s => ev s D from isOpen_ne_fun this continuous_const
  induction D using MvPolynomial.induction_on with
  | C a => simp [ev]; fun_prop
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X _ i h =>
    simp only [map_mul]
    exact h.mul (by simp only [ev,eval₂Hom_X']; fun_prop)

lemma family_coeff (τ : Localization.Away D →+* R) (i) :
    (Eqns.coeffIso _ _) ((family D).map τ) i = τ (algebraMap (ParamRing n) _ (X i)) := by
  rw [Eqns.coeffIso_map, family, LinearEquiv.apply_symm_apply]

lemma eval (hs : s ∈ n.onOpen D) :
    ∃! τ : Localization.Away D →+* ℂ, (family D).map τ = n.eqn s := by
  let h : IsUnit (ev s D) := isUnit_iff_ne_zero.mpr hs
  refine ⟨IsLocalization.Away.lift D h, (Eqns.coeffIso _ _).injective ?_, fun τ e => ?_⟩
  · ext
    rw [family_coeff,n.coeffIso_eqn,IsLocalization.Away.lift_eq,ev,eval₂Hom_X']
  · apply IsLocalization.ringHom_ext (Submonoid.powers D)
    dsimp only at e
    ext1
    · exact Subsingleton.elim ..
    rw [RingHom.comp_apply, ← family_coeff,e,n.coeffIso_eqn,RingHom.comp_apply,
      IsLocalization.Away.lift_eq,ev,eval₂Hom_X']

end

lemma cover (hs : n.Good s) :
    ∃ D, s ∈ n.onOpen D ∧ (family D).Good ∧
      ∃ r, Nonempty (Adapted (family D).scheme r n.p) := by
  let y : Eqns n.fmt (ParamRing n) := (Eqns.coeffIso _ _).symm X
  have ey : y.map (ev s) = n.eqn s := by
    apply (Eqns.coeffIso _ _).injective; ext
    rw [Eqns.coeffIso_map,n.coeffIso_eqn]
    simp [y,ev]
  obtain ⟨D,hD,g⟩ := y.good_basic (ev s) (by rw [ey]; exact hs)
  have gd : (family D).Good := by
    have m : y.map (algebraMap _ _) = family D := by
      apply (Eqns.coeffIso _ _).injective; ext
      rw [Eqns.coeffIso_map]
      simp [y,family]
    rw [← m]
    exact g _ (IsLocalization.Away.algebraMap_isUnit _)
  have : D ≠ 0 := fun e => hD (by rw [e,map_zero])
  have := IsLocalization.Away.isDomain (Localization.Away D) this
  let σ : Localization.Away D →+* ℂ := IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hD)
  have comm (x) : σ (algebraMap _ _ x) = ev s x := IsLocalization.Away.lift_eq ..
  have eq : (family D).map σ = n.eqn s := by
    apply (Eqns.coeffIso _ _).injective; ext
    rw [family_coeff,n.coeffIso_eqn,comm,ev,eval₂Hom_X']
  obtain ⟨r,u,a⟩ := adapted gd hs σ ((family D).cart _ eq)
  obtain ⟨k,b,hb⟩ := IsLocalization.Away.surj D r
  have unit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (D*b)) (D*b)
  rw [map_mul, IsUnit.mul_iff] at unit
  let τ : Localization.Away D →+* Localization.Away (D*b) := IsLocalization.Away.lift D unit.1
  have c (x : ParamRing n) : τ (algebraMap _ _ x) = algebraMap _ _ x :=
    IsLocalization.Away.lift_eq ..
  have m : (family D).map τ = family (D*b) := by
    apply (Eqns.coeffIso _ _).injective; ext
    rw [family_coeff,c,family,LinearEquiv.apply_symm_apply]
  refine ⟨D*b,?_,by rw [← m]; exact gd.map τ,a τ ?_ ((family D).cart _ m)⟩
  · change ev s (D*b) ≠ 0
    rw [map_mul, ← comm b, ← hb, map_mul, map_pow, comm]
    exact mul_ne_zero hD (mul_ne_zero u (pow_ne_zero _ hD))
  · have := unit.2
    rw [← c, ← hb, map_mul, IsUnit.mul_iff] at this
    exact this.1

lemma family_bc (g : (family D).Good) (t : Both T) : BC T (family D).scheme 2 := by
  by_cases e : D = 0
  · apply bc g.smooth t.dr
    intro i _
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away D) D
    have h0 : algebraMap _ (Localization.Away D) D = 0 := by subst D; exact map_zero _
    rw [h0,isUnit_zero_iff] at h
    have := subsingleton_of_zero_eq_one h
    have := Module.subsingleton (Localization.Away D) (M T (family D).scheme i)
    infer_instance
  · have := IsLocalization.Away.isDomain (Localization.Away D) e
    exact base_change g t

variable {r : ℕ}

lemma pull (g : (family D).Good) (a : Adapted (family D).scheme r n.p) :
    AdaptedPull a := by
  intro S _ τ Y c
  have d := family_bc g bd c
  have f := family_bc g bf c
  have e (i) : inc 1 _ 2 (f.basis a.cut i) = d.basis a.full (.inl i) := by
    rw [f.basis_apply,d.basis_apply, ← a.eq]
    exact inc_sp ..
  exact ⟨⟨_,_,e⟩,fun i => (d.basis_apply ..).symm, fun i => (f.basis_apply ..).symm⟩

omit [LocalKit]

lemma evaluated (a : Adapted (family D).scheme r n.p) : ∃ x, Evaluated a x := by
  classical
  choose τ e u using fun (s) (h : s ∈ n.onOpen D) => eval h
  refine ⟨fun i s => if h : s ∈ n.onOpen D
    then compare _ 2 (Full.sp ((family D).cart _ (e s h)) 2 (a.full i)) else 0, ?_⟩
  intro s h σ hσ i
  dsimp only
  rw [dite_eq_left h]
  obtain rfl := u s h σ hσ
  rfl

lemma good (g : (family D).Good) {s} (h : s ∈ n.onOpen D) : n.Good s := by
  obtain ⟨τ,e,-⟩ := eval h
  rw [Deg.Good, ← e]
  exact g.map τ

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement
