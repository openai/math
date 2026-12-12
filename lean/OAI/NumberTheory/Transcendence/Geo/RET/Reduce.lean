module

public import OAI.NumberTheory.Transcendence.Geo.RET.Trace
public import OAI.NumberTheory.Transcendence.Geo.RET.Spread
public import OAI.NumberTheory.Transcendence.Geo.Point.Params
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-!
# Finite RET: reduction to induction for punctured lines

Given a smooth variety, take a nonempty open finite étale over a
nonempty affine open of affine space. Use the trace criterion
to reduce to that open of affine space.

Then projecting away one variable, we view the problem as a
relative one for an open subset of the affine line, over
an affine space with the induction hypothesis.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Analytic

variable {k : Type} [Field k] {s : (Sp k).pt ℂ}

open SFT

/-- Connected finite RET on every nonempty affine open. -/
@[expose] public def OpenRET (X : SFT (Sp k)) (s : (Sp k).pt ℂ) : Prop :=
  ∀ (V : SFT (Sp k)) (i : V ⟶ X) [IsOpenImmersion i.hom]
    [Nonempty V.X] [IsAffine V.X], HasRET V s

@[expose] public def LineStep (s : (Sp k).pt ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι], OpenRET (Params ι k) s →
  ∀ (V : SFT (Params ι k).X) (i : V ⟶ Params Unit (MvPolynomial ι k))
    [IsOpenImmersion i.hom] [Nonempty V.X] [IsAffine V.X],
    HasRET (@SFT.post _ _ V (Params ι k).π (Params ι k).sft) s

private lemma zero_case : OpenRET (Params (Fin 0) k) s := by
  intro V i _ _ _ M _ _ f hf
  have : Subsingleton (V.pt s) := ⟨fun _ _ =>
    (i.isOpenEmbedding_pt s).injective (Params.coord_injective (Subsingleton.elim _ _))⟩
  have : Finite M := Set.finite_univ_iff.mp
    ((hf.finite_fiber (f Classical.ofNonempty)).subset (fun _ _ => Subsingleton.elim _ _))
  have := Covering.t2Space hf.covering
  have : Subsingleton M := PreconnectedSpace.trivial_of_discrete
  let e : M ≃ₜ V.pt s := {
    toEquiv := Equiv.ofBijective f ⟨Function.injective_of_subsingleton _, hf.surjective⟩
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
  exact ⟨V, 𝟙 V, e, inferInstance, inferInstance, funext fun _ => Subsingleton.elim _ _⟩

private lemma spIso {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Sp.map e.toRingHom) := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))

private lemma lineStep_apply {ι : Type} [Finite ι] (h : LineStep s)
    (ih : OpenRET (Params ι k) s) (W : SFT (Sp k)) [Nonempty W.X] [IsAffine W.X]
    (i : W.X ⟶ (Params Unit (MvPolynomial ι k)).X) [IsOpenImmersion i]
    (hw : (i ≫ (Params Unit _).π) ≫ (Params ι k).π = W.π) :
    HasRET W s := by
  have hi : IsSFT (i ≫ (Params Unit _).π) := by
    have := (Params ι k).sft
    refine @IsSFT.of_comp _ ((Params ι k).X) _ _ (Params ι k).π ?_ _
    rw [hw]
    exact W.sft
  let V := @SFT.mk _ _ _ hi
  have he : W = @SFT.post _ _ V (Params ι k).π (Params ι k).sft := by
    cases W
    unfold post
    dsimp only [V]
    congr 1
    exact hw.symm
  rw [he]
  let j : V ⟶ Params Unit _ := ⟨i, rfl⟩
  exact @h ι _ ih V j (inferInstanceAs (IsOpenImmersion i)) (inferInstanceAs (Nonempty W.X))
    (inferInstanceAs (IsAffine W.X))

private lemma params_induction (h : LineStep s) (n : ℕ) : OpenRET (Params (Fin n) k) s := by
  induction n with
  | zero => exact zero_case
  | succ n ih =>
    intro W i hi _ _
    let R := MvPolynomial (Fin n) k
    let e : MvPolynomial Unit R ≃ₐ[k] MvPolynomial (Fin (n+1)) k :=
      ((MvPolynomial.uniqueAlgEquiv R Unit).restrictScalars k).trans
        (MvPolynomial.finSuccEquiv k n).symm
    let g : (Params (Fin (n+1)) k).X ⟶ (Params Unit R).X :=
      Sp.map e.toRingEquiv.toRingHom
    have : IsIso g := spIso _
    apply lineStep_apply h ih W (i.hom ≫ g)
    rw [← i.over, Category.assoc, Category.assoc]
    congr 1
    change Sp.map e.toRingEquiv.toRingHom ≫ Sp.map (algebraMap R (MvPolynomial Unit R)) ≫
      Sp.map (algebraMap k R) = Sp.map (algebraMap k _)
    rw [← Sp.map_comp, ← Sp.map_comp]
    congr 1
    ext x : 1
    exact (congrArg e (IsScalarTower.algebraMap_apply k R (MvPolynomial Unit R) x).symm).trans
      (e.commutes x)

public lemma openRET_params (h : LineStep s) (ι : Type) [Finite ι] :
    OpenRET (Params ι k) s := by
  obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin ι
  let e := MvPolynomial.renameEquiv k a.symm
  let g : Params ι k ⟶ Params (Fin n) k :=
    ⟨Sp.map e.toRingEquiv.toRingHom, ((Sp.map_comp ..).symm).trans
      (congrArg Sp.map (RingHom.ext fun x => e.commutes x))⟩
  have : IsIso g.hom := spIso _
  intro W i _ _ _
  exact @params_induction _ _ _ h n W (i ≫ g)
    (inferInstanceAs (IsOpenImmersion (i.hom ≫ g.hom))) _ _

section

variable {R A : Type} [CommRing R] [CommRing A]

open Set

public lemma nonempty_baseChange_of_injective (V : SFT (Sp R)) [Nonempty V.X] [UniversallyOpen V.π]
    (f : R →+* A) (hf : Function.Injective f) :
    Nonempty (V.baseChange (Sp.map f)).X := by
  change Nonempty (Limits.pullback V.π (Sp.map f) : Scheme)
  rw [← not_isEmpty_iff, Scheme.isEmpty_pullback_iff, Set.not_disjoint_iff]
  have hd : DenseRange (Sp.map f) := by
    change DenseRange (PrimeSpectrum.comap f)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot f).mp hf]
    exact bot_le
  exact hd.inter_open_nonempty _ V.π.isOpenMap.isOpen_range (range_nonempty _)

open scoped nonZeroDivisors

private lemma etale_lqf {X Y : Scheme} (f : X ⟶ Y) [Etale f] : LocallyQuasiFinite f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  let := (f.appLE U V e).hom.toAlgebra
  have := (Etale.etale_appLE (f := f) hU hV e).toAlgebra
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

private lemma shrink_projection [IsDomain R] [IsNoetherianRing R]
    (V : SFT (Sp R)) [Nonempty V.X] [Etale V.π] :
    ∃ (S : Scheme) (g : S ⟶ Sp R), IsOpenImmersion g ∧ IsAffine S ∧
      Nonempty (V.baseChange g).X ∧ IsFinite (V.baseChange g).π := by
  let F := FractionRing R
  let T := V.baseChange (Sp.map (algebraMap R F))
  have he : Etale T.π :=
    inferInstanceAs (Etale (Limits.pullback.snd V.π _))
  have := etale_lqf T.π
  have := T.sft
  have hf := IsFinite.of_locallyQuasiFinite T.π
  obtain ⟨d, hd, h, _⟩ := Spread.shrink_finite_etale R⁰ F V .mk hf he
  exact ⟨_, _, IsOpenImmersion.of_isLocalization d, inferInstance,
    nonempty_baseChange_of_injective V _
      (IsLocalization.injective _ (Submonoid.powers_le.mpr hd)), h⟩

end

variable [Connectivity] [IsAlgClosed k] [Countable k]

private lemma via_chart
    (X : SFT (Sp k)) [Smooth X.π] [PreconnectedSpace X.X]
    {ι : Type} [Finite ι] (h : OpenRET (Params ι k) s)
    (V : SFT (Params ι k).X) [Etale V.π] [Nonempty V.X]
    (i : V.X ⟶ X.X) [IsOpenImmersion i]
    (hw : i ≫ X.π = V.π ≫ (Params ι k).π) :
    HasRET X s := by
  let B := Params ι k
  obtain ⟨S, g, hg, ha, hn, hf⟩ := shrink_projection V
  have : IsSFT g := .mk
  have := B.sft
  let W : SFT (Sp k) := ⟨S, g ≫ B.π⟩
  let l : W ⟶ B := ⟨g, rfl⟩
  let U := V.baseChange g
  have : Nonempty S := hn.map U.π
  have hr := @h W l hg this ha
  let A := @post _ _ U _ W.sft
  let j : A ⟶ W := ⟨U.π, rfl⟩
  let u : A ⟶ X := ⟨(V.cart g).hom ≫ i, by
    rw [Category.assoc, hw, ← Category.assoc, (V.cart g).over, Category.assoc]⟩
  have : IsOpenImmersion u.hom :=
    inferInstanceAs (IsOpenImmersion (Limits.pullback.fst V.π g ≫ i))
  have : Etale j.hom := inferInstanceAs (Etale (Limits.pullback.snd V.π g))
  have : IsFinite j.hom := hf
  have : IsAffine W.X := ha
  have : Nonempty A.X := hn
  intro _ _ _ f
  exact HasRET.of_projection (@hr) u j f

public lemma of_lineStep (h : LineStep s)
    (X : SFT (Sp k)) [Smooth X.π] [ConnectedSpace X.X] :
    HasRET X s := by
  let x : X.X := Classical.ofNonempty
  obtain ⟨U, hu, a, ha, hw⟩ := (X.π.smoothAt x).exists_affineSpace
  let ι := ULift.{0} (Fin (X.π.rdim x))
  let e := (Params.affIso ι k).inv
  let f := a ≫ e.hom
  have hfe : Etale f := by unfold f; infer_instance
  have hw' : U.ι ≫ X.π = f ≫ (Params ι k).π := by
    rw [← hw]
    unfold f
    rw [Category.assoc, e.over]
  have : IsSFT (U.ι ≫ X.π) := by
    have := X.sft
    have : IsSFT U.ι := .mk
    infer_instance
  rw [hw'] at this
  have := (Params ι k).sft
  have : IsSFT f := IsSFT.of_comp f (Params ι k).π
  let V := @SFT.mk _ _ _ this
  have : Etale V.π := hfe
  have : Nonempty V.X := ⟨⟨x, hu⟩⟩
  have : IsOpenImmersion (U.ι : V.X ⟶ X.X) := inferInstanceAs (IsOpenImmersion U.ι)
  intro _ _ _ t
  exact via_chart X (openRET_params h ι) V U.ι hw' t

end OAI.NumberTheory.Transcendence.Analytic
