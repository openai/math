module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Solutions
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-!
# Spectrum

Two density facts about étale loops on a punctured line.

* Geometric kernel: complex loops are dense in the kernel of the projection
  to étale loops over the field.
* Generation: at a rational point, paths made up of a field automorphism and
  a complex loop (one of each) are dense among all loops.

These are relative to a fixed embedding of a field k into ℂ.
Proof adapts `Deep/Lisse/ArchPath`, with some changes particularly
in the clopen argument: we use "colors", the values on elements
of the covering algebra that are integral over k. Two complex points
on the cover can be joined if they have the same such values.
To see this, expand the idempotent of a path component in a k-basis
of ℂ; all its coefficients are integral over k.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open AlgebraicGeometry Site EtSite

/-! ## Field loops (cf. Deep/Lisse/EtFieldPath) -/

variable {k : Type} [Field k]

section

variable (x : (Sp k).GeomPt)

lemma field_dense [CharZero k] :
    Dense {g : EtPath x x | ∃ (σ : x.Ω ≃+* x.Ω) (hσ : σ.toRingHom.comp x.rv = x.rv),
      (EtEmbedding.ofRing _ hσ).path = g} := by
  let := x.rv.toAlgebra
  let e (σ : Gal(x.Ω/k)) : EtEmbedding x x :=
    .ofRing σ.toRingEquiv.toRingHom (DFunLike.ext _ _ σ.commutes)
  let loops : Gal(x.Ω/k) →* EtPath x x :=
    ⟨⟨fun σ => (e σ).path, EtEmbedding.id_path⟩,
      fun σ τ => EtEmbedding.comp_path (e τ) (e σ)⟩
  refine Dense.mono (s₁ := (loops.range : Set (EtPath x x))) ?_ ?_
  · rintro _ ⟨σ,rfl⟩
    exact ⟨σ.toRingEquiv, DFunLike.ext _ _ σ.commutes, rfl⟩

  · apply EtSite.dense
    intro A _ _ _ _ s hs
    let f := Algebra.ofId k x.Ω
    let s' : A →ₐ[k] x.Ω := Sol.equivAlgHom s
    have h (a : A) : s' a ∈ f.range := by
      change s a ∈ (⊥ : IntermediateField k x.Ω)
      apply (Fields.fixed_iff k _).mp
      intro σ
      exact ((e σ).path_trSol s a).symm.trans (DFunLike.congr_fun (hs (loops σ) ⟨σ,rfl⟩) a)
    let u := AlgEquiv.ofInjective f f.injective
    refine ⟨u.symm.toAlgHom.comp (s'.codRestrict _ h), Sol.ext fun a => ?_⟩
    exact congrArg Subtype.val (u.apply_symm_apply ⟨s' a,h a⟩)

end

section

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  [Algebra.Etale R A] [Module.Finite R A]

omit [Module.Finite R A] in
/-- Cf. Cover.reduced in Curves.Patching. -/
lemma reduced_etale [IsDomain R] : _root_.IsReduced A := by
  let K := FractionRing R
  open scoped TensorProduct in
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[R] A)
  open scoped TensorProduct in
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A)
    (Module.Flat.tensorProduct_mk_injective ..)

open Polynomial

variable [IsDomain R]
variable [CharZero k] [Algebra k R] [Algebra k A] [IsScalarTower k R A]

omit [Module.Finite R A] in
lemma unram_color (a : A) (ha : IsIntegral k a) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B)
      (_ : Algebra.Etale k B) (_ : Module.Finite k B)
      (f : Sol ((algebraMap R A).comp (algebraMap k R)) B) (b : B), f b = a := by
  have := reduced_etale (R := R) (A := A)
  let p := minpoly k a
  have pm := minpoly.monic ha
  have ps : p.Separable :=
    PerfectField.separable_iff_squarefree.mpr
      ((minpoly.isRadical k a).squarefree pm.ne_zero)
  have hp : p.eval₂ ((algebraMap R A).comp (algebraMap k R)) a = 0 := by
    rw [← IsScalarTower.algebraMap_eq, ← aeval_def]
    exact minpoly.aeval ..
  exact ⟨AdjoinRoot p, _, _, EtRoot.etale_adjoinRoot _ pm ps,
    .of_basis (AdjoinRoot.powerBasis' pm).basis,
    ⟨AdjoinRoot.lift _ _ hp, fun _ => AdjoinRoot.lift_of ..⟩, _, AdjoinRoot.lift_root hp⟩

variable {x : (Sp R).GeomPt}

lemma kernel_color (p : EtPath x x)
    (h : (spMap (algebraMap k R)).sendPath p = .refl _)
    (s : Sol x.rv A) (a : A) (ha : IsIntegral k a) :
    p.trSol s a = s a := by
  obtain ⟨B,_,_,_,_,f,b,rfl⟩ := unram_color (R := R) a ha
  rw [← res_apply, ← p.trSol_res, h, FPath.trSol_refl]
  rfl

end

-- As Deep/PBC/Integral
lemma integral_idempotent (R : Type*) [CommRing R]
    {S : Type*} [CommRing S] [Algebra R S] {e : S} (he : IsIdempotentElem e) :
    _root_.IsIntegral R e := by
  refine ⟨_, Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
  simp [mul_sub, he.eq]

/-! ## Colors detect components -/

open Curves TensorProduct Groups

section Algebra

-- Lemma as in Groups/Group/Faithful, included privately to minimize imports.
private lemma mem_of_conjugates {ι V : Type} [AddCommGroup V] [Module ℂ V] [Algebra k ℂ]
    {c : ι → ℂ} (li : LinearIndependent k c)
    {s : Finset ι} {a : ι → V} {P : Submodule ℂ V}
    (h : ∀ σ : GalC, Fixes σ k → (∑ i ∈ s, σ (c i) • a i) ∈ P) :
    ∀ i ∈ s, a i ∈ P := by
  intro i hi
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := P), Submodule.mem_dualCoannihilator]
  intro l hl
  refine eq_zero_of_conjugates li (a := fun j => l (a j)) ?_ i hi
  intro σ hσ
  simpa using (Submodule.mem_dualAnnihilator l).mp hl _ (h σ hσ)

variable {A : Type} [CommRing A] [Algebra k A] [Algebra k ℂ]

open Polynomial in
private lemma descend_integral (a : A)
    (h : IsIntegral ℂ (1 ⊗ₜ[k] a : ℂ ⊗[k] A)) : IsIntegral k a := by
  contrapose h
  rw [← isAlgebraic_iff_isIntegral, ← Transcendental, transcendental_iff_injective] at h ⊢
  let f := (Algebra.TensorProduct.map (AlgHom.id k ℂ) (aeval a)).comp
    (polyEquivTensor k ℂ).toAlgHom
  have e : f.toRingHom = (aeval (R := ℂ) (1 ⊗ₜ[k] a : ℂ ⊗[k] A)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [f]
    · simp [f]
  change Function.Injective (aeval _).toRingHom
  rw [← e]
  exact (Module.Flat.lTensor_preserves_injective_linearMap
    (aeval a).toLinearMap h).comp (polyEquivTensor k ℂ).injective

private lemma expand_basis {ι : Type} (b : Module.Basis ι k ℂ) (e : ℂ ⊗[k] A) :
    ∃ (s : Finset ι) (a : ι → A), e = ∑ i ∈ s, b i ⊗ₜ[k] a i := by
  let c := b.baseChange A
  let d := TensorProduct.comm k A ℂ
  let u := c.repr (d.symm e)
  refine ⟨u.support,u, d.symm.injective ?_⟩
  refine (c.linearCombination_repr (d.symm e)).symm.trans ?_
  simp [Finsupp.linearCombination_apply,u,c,d,Finsupp.sum, smul_tmul',
    -Module.Basis.linearCombination_repr]

private lemma expand_idem {ι : Type} (b : Module.Basis ι k ℂ)
    (e : ℂ ⊗[k] A) (he : IsIdempotentElem e) :
    ∃ (s : Finset ι) (a : ι → A), e = ∑ i ∈ s, b i ⊗ₜ[k] a i ∧
      ∀ i ∈ s, IsIntegral k (a i) := by
  obtain ⟨s,a,rfl⟩ := expand_basis b e
  refine ⟨s,a,rfl,fun i hi => descend_integral _ ?_⟩
  refine mem_of_conjugates b.linearIndependent (a := fun i => (1 ⊗ₜ[k] a i : ℂ ⊗[k] A))
    (P := (integralClosure ℂ _).toSubmodule) ?_ i hi
  intro σ hσ
  simp only [smul_tmul', smul_eq_mul, mul_one]
  let t := Algebra.TensorProduct.map hσ.algEquiv.toAlgHom (AlgHom.id k A)
  have h := integral_idempotent ℂ (he.map t)
  rw [map_sum] at h
  simp only [t,Algebra.TensorProduct.map_tmul] at h
  exact h

end Algebra

lemma joined_of_color [Cover.Clopen] {L : Line k} (A : Cover L)
    (s : k →+* ℂ) (x y : A.Pt s)
    (h : ∀ a : A, IsIntegral k a → x a = y a) : Joined x y := by
  let := s.toAlgebra
  have := Covering.locallyPath (A.isCoveringMap s)
  let t := RingHom.id ℂ
  let f : (A.tensor ℂ).Pt t → A.Pt s := fun z => z.restrictTensor
  have hc : Continuous f := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  obtain ⟨e,he,eq⟩ := Cover.Clopen.exists_idempotent _ t _
    ((IsClopen.pathComponent x).preimage hc)
  let g : A.Pt s → (A.tensor ℂ).Pt t := Sol.extendTensor (A := A) (R := k) (σ := t)
  have fg (z) : f (g z) = z := by
    ext a
    change Sol.extendTensor (σ := t) z (1 ⊗ₜ[k] a) = _
    rw [Sol.extendTensor_tmul,map_one, one_mul]
  have ex (z) : g z e = 1 ↔ Joined x z := by
    rw [eq, Set.mem_preimage, fg]; rfl
  rw [← ex, ← (ex x).mpr (Joined.refl x)]
  let b := Module.Free.chooseBasis k ℂ
  obtain ⟨I,a,rfl,ha⟩ := expand_idem b e he
  change Sol.extendTensor (σ := t) y (∑ i ∈ I, b i ⊗ₜ[k] a i) =
    Sol.extendTensor (σ := t) x (∑ i ∈ I, b i ⊗ₜ[k] a i)
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Sol.extendTensor_tmul, Sol.extendTensor_tmul,h _ (ha i hi)]

/-! ## Path colors -/

open Premeasurement Betti

variable {n r : ℕ} {S : Scene n r k} {P : Shape}

section

variable (S)
variable (s : k →+* ℂ) (A : Cover S.line)

def trackFiber (z : S.plane s) :
    A.Fiber s z ≃ TrackPt A (pano S s z) :=
  (A.fiberEquiv _ (S.on_plane z).isUnit).trans
    (solCast (show (Arch.toGeomPt (pano S s z)).rv = coord S s z from Sp.pre_map _).symm)

variable [EtaleAnFacts] {z w : S.plane s}

lemma colored_walk [Cover.Clopen]
    (u : TrackPt A (pano S s z)) (v : TrackPt A (pano S s w))
    (h : ∀ a : A, IsIntegral k a → (u a : ℂ) = v a) :
    ∃ p : πpath z w, (Arch.path (pano S s) p).trSol u = v := by
  obtain ⟨x,rfl⟩ := (trackFiber S s A z).surjective u
  obtain ⟨y,rfl⟩ := (trackFiber S s A w).surjective v
  obtain ⟨p⟩ := joined_of_color A s x.val y.val h
  let q : Path z w := (p.map (A.continuous_proj s)).cast
    (Subtype.ext x.prop).symm (Subtype.ext y.prop).symm
  refine ⟨.mk q, (track_iff ..).mp ⟨fun i => trackFiber S s A (q i) ⟨p i,rfl⟩, ?_⟩⟩
  exact fun a => ⟨(Sol.continuous_apply a).comp p.continuous,
    DFunLike.congr_fun p.source _, DFunLike.congr_fun p.target _⟩

open Polynomial in
lemma walk_color (p : πpath z w) (u : TrackPt A (pano S s z))
    (a : A) (ha : IsIntegral k a) :
    ((Arch.path (pano S s) p).trSol u a : ℂ) = u a := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  obtain ⟨v,hv⟩ := (track_iff (pano S s) p u _).mpr rfl
  obtain ⟨hc,h0,h1⟩ := hv a
  have hf : (Set.range (fun i => (v i a : ℂ))).Finite := by
    let := s.toAlgebra
    obtain ⟨P,hP,e⟩ := ha
    refine (finite_setOfPred_isRoot (hP.map s).ne_zero).subset ?_
    rintro _ ⟨i,rfl⟩
    let f : A →ₐ[k] ℂ := Sol.equivAlgHom ((trackFiber S s A (p i)).symm (v i)).val
    change (P.map (algebraMap k ℂ)).eval (f a) = 0
    change aeval a P = 0 at e
    rw [eval_map,← aeval_def,aeval_algHom_apply,e,map_zero]
  rw [← h0, ← h1]
  exact ((isPreconnected_range hc).isDiscrete_iff_subsingleton.mp hf.isDiscrete)
    (Set.mem_range_self _) (Set.mem_range_self _)

end

variable {x y z : Port S P}

/-- Path acts on color values via σ. -/
def Color (p : Scan x y) (σ : GalC) : Prop :=
  ∀ (A : Cover S.line) (u : Sol x.geo.rv A) (a : A),
    IsIntegral k a → (p.trSol u a : ℂ) = σ (u a)

lemma Color.trans {p : Scan x y} {q : Scan y z} {σ τ : GalC}
    (hp : Color p σ) (hq : Color q τ) :
    Color (p.trans q) (τ * σ) := by
  intro A u a ha
  rw [FPath.trSol_trans,Equiv.trans_apply]
  exact (hq _ _ _ ha).trans (congrArg τ (hp _ _ _ ha))

lemma Color.symm {p : Scan x y} {σ : GalC} (hp : Color p σ) :
    Color p.symm σ⁻¹ := by
  intro A v a ha
  obtain ⟨u,rfl⟩ := p.trSol.surjective v
  rw [FPath.trSol_symm, Equiv.symm_apply_apply]
  exact ((congrArg σ.symm (hp _ _ _ ha)).trans (σ.symm_apply_apply _)).symm

lemma fieldEmb_color {a} (hx : x.At a) (hy : y.At a)
    (σ : GalC) (hσ : ∀ b, σ (x.s b) = y.s b) :
    Color (fieldEmb x y hx hy σ hσ).path σ :=
  fun _ u a _ => (fieldEmb x y hx hy σ hσ).path_trSol u a

variable [EtaleAnFacts]

abbrev loopWalk (x : Port S P) (p : πpath x.z x.z) : Scan x x :=
  Arch.path (pano S x.s) p

abbrev rideWalk [StiffGeometry] (x : Port S P) {w} (p : πpath x.z w) : Scan x (x.ride p) :=
  Arch.path (pano S x.s) p

lemma loopWalk_color (x : Port S P) (p : πpath x.z x.z) :
    Color (loopWalk x p) 1 :=
  fun A u a ha => walk_color S x.s A p u a ha

lemma rideWalk_color [StiffGeometry] (x : Port S P) {w} (p : πpath x.z w) :
    Color (rideWalk x p) 1 :=
  fun A u a ha => walk_color S x.s A p u a ha

lemma closure_of_color [Cover.Clopen] {p : Scan x x} (hp : Color p 1) :
    p ∈ closure (Set.range (loopWalk x)) := by
  refine mem_closure_iff_nhds.mpr (fun U hU => ?_)
  obtain ⟨A,_,_,_,_,u,hu⟩ := p.nhds_basis_sol hU
  obtain ⟨w,hw⟩ := colored_walk S x.s (Cover.ofRing S.line A) u (p.trSol u)
    (fun a ha => (hp (Cover.ofRing S.line A) u a ha).symm)
  exact ⟨loopWalk x w, hu _ hw, w, rfl⟩

/-! ## Field and walk generation -/

section
variable [CharZero k]

omit [EtaleAnFacts] in
lemma color_of_kernel {p : Scan x x}
    (hp : (spMap (algebraMap k S.line.R)).sendPath p = .refl _) :
    Color p 1 :=
  fun _ u a ha => kernel_color p hp u a ha

def fieldLoops (x : Port S P) {a} (hx : x.At a) : Set (Scan x x) :=
  {p | ∃ (σ : GalC) (hσ : ∀ b, σ (x.s b) = x.s b), (fieldEmb x x hx hx σ hσ).path = p}

omit [EtaleAnFacts] in
lemma fieldLoops_surj (x : Port S P) {a} (hx : x.At a)
    (q : EtPath (spMap (algebraMap k S.line.R) x.geo) (spMap (algebraMap k S.line.R) x.geo)) :
    ∃ p ∈ closure (fieldLoops x hx),
      (spMap (algebraMap k S.line.R)).sendPath p = q := by
  let F := spMap (algebraMap k S.line.R)
  have rv : (F x.geo).rv = x.s :=
    (x.geo.rv_push _).trans (by rw [x.rv]; exact coord_base ..)
  refine closure_minimal (t := F.sendPath '' closure (fieldLoops x hx))
    ?_ ((isClosed_closure.isCompact.image F.continuous_sendPath).isClosed) (field_dense _ q)
  rintro _ ⟨σ,hσ,rfl⟩
  have h (b) : (σ (x.s b) : ℂ) = x.s b := by
    rw [← rv]
    exact DFunLike.congr_fun hσ b
  refine ⟨_, subset_closure ⟨σ,h,rfl⟩, ?_⟩
  exact ((fieldEmb x x hx hx σ h).sendPath_path _).trans (congrArg EtEmbedding.path (by ext; rfl))

lemma scan_induction [Cover.Clopen] (x : Port S P) {a} (hx : x.At a)
    (D : Scan x x → Prop) (hc : IsClosed {p | D p})
    (h : ∀ (σ : GalC) (hσ : ∀ b, σ (x.s b) = x.s b) (w),
      D ((fieldEmb x x hx hx σ hσ).path.trans (loopWalk x w)))
    (p) : D p := by
  obtain ⟨q,hq,e⟩ := fieldLoops_surj x hx ((spMap (algebraMap k S.line.R)).sendPath p)
  have col : Color (q.symm.trans p) 1 := color_of_kernel (by
    rw [Geom.sendPath_trans,Geom.sendPath_symm,e,FPath.symm_trans])
  have hw := closure_of_color col
  rw [← p.refl_trans, ← q.trans_symm, FPath.trans_assoc]
  exact closure_minimal
    (by rintro ⟨_,_⟩ ⟨⟨σ,hσ,rfl⟩,⟨w,rfl⟩⟩; exact h σ hσ w)
    (hc.preimage FPath.continuous_trans)
    (show (q,q.symm.trans p) ∈ closure (fieldLoops x hx ×ˢ Set.range (loopWalk x)) by
      rw [closure_prod_eq]; exact ⟨hq,hw⟩)

end

/-! ## Mod-level actions -/

open Matrix

variable [StiffGeometry]

abbrev Bit (P : Shape) (m : ℕ) := P.I → ZMod m

namespace Sweep

variable (D : Sweep S P)

lemma symm (p : Scan x y) : D.ρ y x p.symm = (D.ρ x y p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← D.trans, FPath.trans_symm, D.refl])

def modMap (m : ℕ) [NeZero m] (p : Scan x y) : GL P.I (ZMod m) :=
  GeneralLinearGroup.map (ZHat.mod m) (D.ρ x y p)

variable (m : ℕ) [NeZero m]

lemma mod_refl (x : Port S P) : D.modMap m (.refl _ : Scan x x) = 1 := by
  rw [modMap,D.refl,map_one]

lemma mod_trans (p : Scan x y) (q : Scan y z) :
    D.modMap m (p.trans q) = D.modMap m q * D.modMap m p := by
  rw [modMap, D.trans, map_mul]; rfl

lemma mod_symm (p : Scan x y) : D.modMap m p.symm = (D.modMap m p)⁻¹ := by
  rw [modMap,D.symm,map_inv]; rfl

lemma mod_mon (x : Port S P) (w : πpath x.z x.z) :
    D.modMap m (loopWalk x w) = GeneralLinearGroup.map (algebraMap ℤ (ZMod m)) (x.mon w) := by
  rw [modMap,loopWalk,D.mon]
  ext i j
  exact DFunLike.congr_fun (Subsingleton.elim ((ZHat.mod m).comp (algebraMap ℤ _))
    (algebraMap ℤ (ZMod m))) ((x.mon w).val i j)

lemma mod_ride (x : Port S P) {w} (p : πpath x.z w) :
    D.modMap m (rideWalk x p) = 1 := by
  rw [modMap,rideWalk,D.ride,map_one]

lemma local_mod (x : Port S P) : IsLocallyConstant (fun p : Scan x x => D.modMap m p) := by
  have c : Continuous (fun p : Scan x x => (D.modMap m p).val) :=
    (Units.continuous_val.comp (D.cont x)).matrix_map (ZHat.continuous_mod m)
  refine (IsLocallyConstant.iff_exists_open _).mpr (fun p =>
    ⟨_, (isOpen_discrete {(D.modMap m p).val}).preimage c, rfl, ?_⟩)
  exact fun _ h => Units.ext h

variable {m}

abbrev send (p : Scan x y) (v : Bit P m) : Bit P m :=
  (D.modMap m p).val *ᵥ v

lemma send_trans (p : Scan x y) (q : Scan y z) (v : Bit P m) :
    D.send (p.trans q) v = D.send q (D.send p v) := by
  simp only [send,mod_trans,Units.val_mul,mulVec_mulVec]

lemma send_refl (x : Port S P) (v : Bit P m) :
    D.send (.refl _ : Scan x x) v = v := by simp [send,mod_refl]

def perm (p : Scan x y) : Equiv.Perm (Bit P m) where
  toFun := D.send p
  invFun := D.send p.symm
  left_inv v := by rw [← send_trans,FPath.trans_symm,send_refl]
  right_inv v := by rw [← send_trans,FPath.symm_trans,send_refl]

lemma send_bijective (p : Scan x y) : Function.Bijective (D.send (m := m) p) :=
  (D.perm p).bijective

/-! ## Propagate labels from a single port -/

variable {R A : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
variable (ι : R →+* S.line.R)

lemma labels (x : Port S P) (f : Bit P m → Sol (x.over ι).rv A)
    (hf : ∀ p : Scan x x, ∀ v,
      ((siteOver ι).sendPath p).trSol (f v) = f (D.send p v)) :
    ∃ b : Labels A ι D m, b.val x = f := by
  let r (y : Port S P) : Scan x y := (path_nonempty x.geo y.geo).some
  let v (y) (u : Bit P m) :=
    ((siteOver ι).sendPath (r y)).trSol (f (D.send (r y).symm u))
  have h {y} (p : Scan x y) (u) :
      v y (D.send p u) = ((siteOver ι).sendPath p).trSol (f u) := by
    unfold v
    rw [← send_trans,← hf,← Equiv.trans_apply, ← FPath.trSol_trans,
      ← Geom.sendPath_trans,FPath.trans_assoc,FPath.symm_trans,FPath.trans_refl]
  refine ⟨⟨v, ?_⟩,funext fun u => ?_⟩
  · intro y z p u
    obtain ⟨u,rfl⟩ := (D.send_bijective (r y)).2 u
    change _ = v z (D.send p _)
    rw [← send_trans,h,h,Geom.sendPath_trans,FPath.trSol_trans]
    rfl
  · specialize h (.refl _ : Scan x x) u
    rw [send_refl,Geom.sendPath_refl,FPath.trSol_refl] at h
    exact h

end Sweep

/-! ## Absolute radio -/

open LaurentSeries
open scoped LaurentSeries

/-- Labels on an ordinary-line cover, with a tone. -/
structure Radio (D : Sweep S P) (m : ℕ) [NeZero m] where
  A : Cover S.line
  val (x : Port S P) : Bit P m → Sol x.geo.rv A
  compat {x y : Port S P} (p : Scan x y) (v) : p.trSol (val x v) = val y (D.send p v)
  series : Sol (algebraMap S.line.R k⸨X⸩) A
  guard (f : A) : Guarded S (series f)
  cusp (x : Port S P) (δ : ℝ) (hδ : ∀ t ∈ S.poles x.s, t ≠ 0 → δ ≤ ‖t‖)
    {v} (hv : Brought S x.s δ x.z v) (f : A) :
    HasSumAt (mapHom x.s (series f)) x.z (val x (fun j => (x.seat.coords v j : ZMod m)) f)

section
variable (A : Cover S.line)

def recast (x : Port S P) :
    Sol x.geo.rv A ≃ Sol (x.over (RingHom.id S.line.R)).rv A :=
  solCast (x.geo.rv_push (RingHom.id _)).symm

omit [EtaleAnFacts] [StiffGeometry] in
lemma recast_tr (p : Scan x y) (u : Sol x.geo.rv A) :
    ((siteOver (RingHom.id S.line.R)).sendPath p).trSol (recast A x u) =
      recast A y (p.trSol u) :=
  p.trSol_res (σ := RingHom.id _) u
    (show Sol _ A from ⟨RingHom.id A, fun _ => rfl⟩)
end

variable {m : ℕ} [NeZero m]

lemma Radar.radio (D : Radar S P) (x : Port S P)
    {I : Type} [Finite I]
    (act : Scan x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act)
    (f : Bit P m → I)
    (hf : ∀ p v, f (D.toSweep.send p v) = act p (f v)) :
    ∃ r : Radio D.toSweep m, ∃ e : I ≃ Sol x.geo.rv r.A,
      (∀ p : Scan x x, ∀ i, p.trSol (e i) = e (act p i)) ∧
      ∀ v, e (f v) = r.val x v := by
  obtain ⟨A,_,_,_,_,e,he⟩ := realize act hc
  let C := Cover.ofRing S.line A
  have hr (p : Scan x x) (v) :
      ((siteOver (RingHom.id S.line.R)).sendPath p).trSol (recast C x (e (f v))) =
        recast C x (e (f (D.toSweep.send p v))) := by
    erw [recast_tr, hf]
    exact congrArg _ (he p _)
  obtain ⟨b,hb⟩ := D.toSweep.labels _ x _ hr
  have : Nonempty (Port S P) := ⟨x⟩
  obtain ⟨L,hL⟩ := D.tone _ b
  refine ⟨⟨C, fun y v => (recast C y).symm (b.val y v), ?_, L, hL.bounds,
      fun y d hd _ hv a => (hasSumAt_mapHom ..).mpr (hL.cusp y d hd hv a)⟩,
    e, he, fun v => (recast C x).eq_symm_apply.mpr (congrFun hb v).symm⟩
  intro y z p v
  rw [Equiv.eq_symm_apply, ← recast_tr, Equiv.apply_symm_apply]
  exact b.compat p v

variable (m) in
lemma Radar.faithful (D : Radar S P) (x : Port S P) :
    ∃ r : Radio D.toSweep m, ∀ y, Function.Bijective (r.val y) := by
  let act : Scan x x →* Equiv.Perm (Bit P m) :=
    ⟨⟨D.toSweep.perm, Equiv.ext (D.toSweep.send_refl x)⟩,
      fun p q => Equiv.ext (D.toSweep.send_trans q p)⟩
  have hc : IsLocallyConstant act := by
    refine (IsLocallyConstant.iff_exists_open _).mpr (fun p =>
      ⟨_, D.toSweep.local_mod m x {D.toSweep.modMap m p}, rfl, ?_⟩)
    intro q h
    change D.toSweep.modMap m q = _ at h
    refine Equiv.ext (fun v => ?_)
    change (D.toSweep.modMap m q).val *ᵥ v = (D.toSweep.modMap m p).val *ᵥ v
    rw [h]
  obtain ⟨r,e,-,he⟩ := D.radio x act hc id (fun _ _ => rfl)
  refine ⟨r,fun y => ?_⟩
  obtain ⟨p⟩ := path_nonempty x.geo y.geo
  have eq : p.trSol ∘ e = r.val y ∘ D.toSweep.send p :=
    funext fun v => (congrArg p.trSol (he v)).trans (r.compat p v)
  apply ((D.toSweep.send_bijective (m := m) p).of_comp_iff _).mp
  rw [← eq]
  exact p.trSol.bijective.comp e.bijective

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
