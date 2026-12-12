module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgTwist
public import OAI.NumberTheory.Transcendence.Modularity.Galois.FiniteChar
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgPar
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgExtract
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic


noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Spec

open Nat (Primes)
open Arith Arith.Local Matrix GLq

variable {p q : Primes}

lemma doub_zero (f : NF 0) (K) (h : (f.loc q).Fixed K = ⊥)
    {v} (hv : v ∈ (Doub f q).Fixed K) : v = 0 :=
  funext fun i => h.le ((doub_fixed ..).mp hv i)

lemma test_pair {V : Type*} [AddCommGroup V] [Module ℂ V] {v : Fin 2 → V} (hv : v ≠ 0) :
    ∃ a : Pair, a ≠ 0 ∧ ∀ A : Mat, ∀ b : ℂ, rot A v = b • v → A *ᵥ a = b • a := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℂ hi
  refine ⟨fun j => L (v j), fun e => one_ne_zero (hL.symm.trans (congrFun e i)),
    fun A b h => funext fun j => ?_⟩
  rw [← rot_complex, rot_map, h, Pi.smul_apply, map_smul]
  rfl

variable (S : Spec p)

def Fix (R : GR (GQp q) ℂ) (a : Pair) : Prop :=
  ∀ σ ∈ inertia q, (R σ).val *ᵥ a = a

section

variable [Kit] (h : q ≠ p) (f : NF 0)

include h in
lemma graph_nonzero (D : Definite {q}) (hd : (D.transferOne f).Fixed (Dq.U q) ≠ ⊥) :
    (f.loc q).Fixed (I q) ≠ ⊥ ∧ ∃ a : Pair, a ≠ 0 ∧ Fix ((S.rho f).loc q) a := by
  obtain ⟨F,hF,hx⟩ := (Kit.res p q h).graph (f.away_ai _).irred (f.away_noncommute _)
    ((SSFGlue.functions q D f).mpr hd)
  obtain ⟨v,rfl⟩ := (S.realize f q).surjective F
  have hv : v ≠ 0 := fun e => hF (by rw [e, map_zero])
  refine ⟨fun e => hv (doub_zero f _ e (S.fixed_of_realize f q (fun x => (hx x).2))), ?_⟩
  obtain ⟨a,ha,he⟩ := test_pair hv
  refine ⟨a, ha, fun σ hσ => ?_⟩
  apply (he _ 1 ?_).trans (one_smul ..)
  rw [one_smul]
  refine (S.realize f q).injective (DFunLike.ext _ _ fun x => ?_)
  exact (S.gal_realize f q _ _ x).symm.trans ((hx x).1 σ hσ)

variable {χ : GLq.X q} (hst : IsSt (f.loc q) χ)
include hst

include S in
lemma no_spherical (F : (f.away {q}).Hom' (HAway p q))
    (hF : ∀ x, Spherical p q (F x)) : F = 0 := by
  obtain ⟨v,rfl⟩ := (S.realize f q).surjective F
  have hk : (f.loc q).Fixed (GLq.K q) = ⊥ := by
    by_contra hk
    obtain ⟨_,_,hp,-⟩ := (GLq.Spherical.k_iff (f.generic q)).mp hk
    exact Classify.ps_not_st (f.generic q) hp _ hst
  change S.realize f q v = _
  rw [doub_zero f _ hk (S.fixed_of_realize f q hF), map_zero]

variable (hu : iner q χ = 1)
include h hu

lemma st_frob {a} (ha : Fix ((S.rho f).loc q) a) :
    ((S.rho f).loc q (Frob q)).val *ᵥ a = (q.val * χ (πq q)) • a := by
  have hi := (GLq.Spherical.i_iff (f.generic q)).mpr (.inr ⟨_,hst,hu⟩)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  have hw := GLq.Spherical.W_st (f.generic q) hst hu hv
  apply outer_injective hne
  apply (S.realize f q).injective
  refine DFunLike.ext _ _ fun x => ?_
  let z : Doub f q := outer v a
  have hz : z ∈ (Doub f q).Fixed (I q) := doub_fixed_outer f q hv a
  have hw' : (Doub f q).ρ (W q) z = (-χ (πq q)) • z := by
    rw [doub_act_outer, hw]
    exact funext fun i => smul_comm (a i) _ _
  rw [← rot_outer]
  change S.realize f q (rot (S.rho f (FrobQ q)).val z) x = _
  rw [← gal_realize, (Kit.res p q h).fricke (f.away_ai _).irred (f.away_noncommute _)
    (S.no_spherical f hst), act_realize, hw', map_smul, map_smul, map_smul]
  · change -(q.val • (-χ (πq q) • _)) = (_ * χ (πq q)) • S.realize f q z x
    rw [mul_smul, neg_smul, Nat.cast_smul_eq_nsmul, smul_neg, neg_neg]
    rfl
  · refine fun y => ⟨fun σ hσ => ?_, fun _ => S.fixed_realize f q hz y⟩
    rw [gal_realize, rot_outer, show (S.rho f (loc q σ)).val *ᵥ a = a from ha σ hσ]

lemma st_not_fix : ¬ ∀ a, Fix ((S.rho f).loc q) a := by
  intro h0
  have hscalar : ((S.rho f).loc q (Frob q)).val =
      (q.val * χ (πq q)) • (1 : Mat) := by
    refine Matrix.toLin'.injective (LinearMap.ext fun a => ?_)
    rw [toLin'_apply, toLin'_apply, smul_mulVec, one_mulVec]
    exact S.st_frob h f hst hu (h0 _)
  have hd := S.det_param h f (.inr ⟨hst,rfl⟩)
    (show IsArt q (πq q) (Frob q) from prime_eq_pi ▸ isArt_art _)
  change (((S.rho f).loc q (Frob q)).val).det = _ at hd
  rw [hscalar, det_smul, Fintype.card_fin, det_one, mul_one, sq, SmChar.div_apply, ν_πq,
    div_inv_eq_mul, mul_comm (χ _) q.val] at hd
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.ne_zero
  have he := mul_right_cancel₀ (mul_ne_zero hq (χ.ne_zero _)) hd
  have : (q : ℂ) = 1 := mul_right_cancel₀ (χ.ne_zero _) (he.trans (one_mul _).symm)
  exact q.2.ne_one (by exact_mod_cast this)

end

lemma col_zpow {A : GL2} {b : ℂ} (hb : b ≠ 0) {v : Pair} (e : A.val *ᵥ v = b • v) (n : ℤ) :
    (A ^ n).val *ᵥ v = (b ^ n) • v := by
  have ee : (A⁻¹).val *ᵥ v = b⁻¹ • v := by
    rw [eq_comm, inv_smul_eq_iff₀ hb, ← mulVec_smul, ← e, mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_add₀ hb, zpow_one, zpow_one, Units.val_mul, ← mulVec_mulVec,
      e, mulVec_smul, ih, mul_comm, mul_smul]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_add₀ hb, zpow_neg_one, zpow_neg_one, Units.val_mul,
      ← mulVec_mulVec, ee, mulVec_smul, ih, mul_comm, mul_smul]

structure StLaw (R : GR (GQp q) ℂ) (χ : GLq.X q) : Prop where
  line : ∃ a : Pair, a ≠ 0 ∧ ∀ {x σ}, IsArt q x σ →
    (R σ).val *ᵥ a = (χ x / ν q x) • a
  ram : ∃ σ ∈ inertia q, ∃ x, IsArt q x σ ∧
    (R σ).val ≠ χ x • (1 : Mat)

section

variable [Kit] (h : q ≠ p) (f : NF 0) {χ : GLq.X q} (hst : IsSt (f.loc q) χ)
include h hst

lemma st_base (hu : iner q χ = 1) : StLaw ((S.rho f).loc q) χ where
  line := by
    obtain ⟨D⟩ := hasDefinite q
    obtain ⟨-,a,ha,he⟩ := S.graph_nonzero h f D (JLSingle.st_unit D hst hu)
    refine ⟨a,ha,fun {x σ} hσ => ?_⟩
    obtain ⟨n,i,hi,rfl,rfl⟩ := (isArt_iff_exists x σ).mp hσ
    have ef : ((S.rho f).loc q (Frob q)).val *ᵥ a = ((χ / ν q) (πq q)) • a := by
      rw [S.st_frob h f hst hu he, SmChar.div_apply, ν_πq, div_inv_eq_mul, mul_comm]
    rw [map_mul, map_zpow, Units.val_mul, ← mulVec_mulVec, he _ hi,
      col_zpow ((χ / ν q).ne_zero _) ef, ← SmChar.div_apply, map_mul, map_zpow, prime_eq_pi,
      ← label, trivial_label (α := χ / ν q) (by simp [hu]) i, mul_one]
  ram := by
    by_contra! hn
    apply S.st_not_fix h f hst hu
    intro a σ hσ
    rw [hn σ hσ _ (art_label hσ), trivial_label hu, one_smul, one_mulVec]

end

lemma StLaw.descend {R R' : GR (GQp q) ℂ} {χ ν' : GLq.X q}
    (h : StLaw R' (ν' * χ)) (e : Pair ≃ₗ[ℂ] Pair)
    (he : ∀ {x σ}, IsArt q x σ → ∀ a, (R' σ).val *ᵥ e a = ν' x • e ((R σ).val *ᵥ a)) :
    StLaw R χ where
  line := by
    obtain ⟨b,hb,hL⟩ := h.line
    obtain ⟨a,rfl⟩ := e.surjective b
    refine ⟨a,fun h0 => hb (by rw [h0,map_zero]),fun {x σ} hσ => e.injective ?_⟩
    apply smul_right_injective _ (ν'.ne_zero x)
    beta_reduce
    rw [← he hσ, hL hσ, map_smul, SmChar.mul_apply, mul_div_assoc, mul_smul]
  ram := by
    obtain ⟨σ,hσ,x,hx,hne⟩ := h.ram
    refine ⟨σ,hσ,x,hx,fun hz => hne (Matrix.toLin'.injective (LinearMap.ext fun b => ?_))⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [toLin'_apply, toLin'_apply, he hx, hz, smul_mulVec, smul_mulVec,
      one_mulVec, one_mulVec, map_smul, SmChar.mul_apply, mul_smul]

section

variable {π τ : Rep.{0} ℂ (GLq q)}

lemma super_transport (e : π.IsEquiv τ) (hs : Super τ) : Super π := by
  obtain ⟨w⟩ := e.symm
  intro α β F
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨x,rfl⟩ := w.toLinearEquiv.surjective x
  exact DFunLike.congr_fun (hs α β (F.comp' w.hom')) x

lemma st_transport {χ} (e : π.IsEquiv τ) (hs : IsSt τ χ) : IsSt π χ := by
  obtain ⟨w⟩ := e
  obtain ⟨F,hF⟩ := hs
  refine ⟨F.comp' w.hom',fun hz => hF (DFunLike.ext _ _ fun x => ?_)⟩
  obtain ⟨x,rfl⟩ := w.toLinearEquiv.surjective x
  exact DFunLike.congr_fun hz x

end

section

variable [Kit] (h : q ≠ p) (f : NF 0) {χ : GLq.X q} (hst : IsSt (f.loc q) χ)
include h hst

theorem st_law : StLaw ((S.rho f).loc q) χ := by
  obtain ⟨f',hf',e,he⟩ := S.twist_local f ((iner q χ)⁻¹)
  exact (S.st_base h f' (st_transport hf' (Classify.st_twist hst _)) (by simp)).descend e he

theorem trace_st {x σ} (hσ : IsArt q x σ) :
    ((S.rho f).loc q).tr σ = χ x + (χ / ν q) x := by
  obtain ⟨a,ha,he⟩ := (S.st_law h f hst).line
  have hr : Root ((S.rho f).loc q σ) ((χ / ν q) x) :=
    Root.col.mpr ⟨a,ha,by rw [he hσ, SmChar.div_apply]⟩
  exact (hr.trace ((S.det_param h f (.inr ⟨hst,rfl⟩) hσ).trans (mul_comm ..))).trans (add_comm ..)

end

/-! ## Supercuspidal. -/

section

variable (f : NF 0)

lemma outer_ksup {v} (hv : v ∈ Ksup ((f.loc q).res' (GLq.K q))) (a) :
    outer v a ∈ Ksup ((Doub f q).res' (GLq.K q)) := by
  let L : f.loc q →ₗ[ℂ] Doub f q := {
    toFun x := outer x a
    map_add' _ _ := funext fun i => smul_add (a i) _ _
    map_smul' _ _ := funext fun i => smul_comm (a i) _ _ }
  exact Ksup.map' ((f.loc q).res' (GLq.K q)) ((Doub f q).res' (GLq.K q)) L
    (fun k x => (doub_act_outer f q k x a).symm) hv

variable [Kit] (h : q ≠ p)

include h in
lemma doub_not_fix {v} (hv : v ∈ Ksup ((Doub f q).res' (GLq.K q)))
    (he : ∀ σ ∈ inertia q, rot ((S.rho f).loc q σ).val v = v) : v = 0 := by
  apply (S.realize f q).injective
  rw [map_zero]
  refine DFunLike.ext _ _ fun x => (Kit.res p q h).ksup _
    (Ksup.map' ((Doub f q).res' (GLq.K q)) (HK p q) (S.realizeAt f q x)
      (fun k v => (S.act_realize f q k v x).symm) hv) ?_
  intro σ hσ
  rw [gal_realize, show rot (S.rho f (loc q σ)).val v = v from he σ hσ]

variable (hs : Super (f.loc q))
include hs

lemma exists_k : ∃ v ∈ Ksup ((f.loc q).res' (GLq.K q)), v ≠ 0 := by
  obtain ⟨v,hn,hv⟩ := Readout.ksup (f.generic q) hs
  exact ⟨v,hv,hn⟩

include h in
lemma super_not_fix {a} (ha : Fix ((S.rho f).loc q) a) : a = 0 := by
  obtain ⟨v,hv,hn⟩ := exists_k f hs
  apply outer_injective hn
  rw [map_zero]
  apply S.doub_not_fix f h (outer_ksup f hv a)
  intro σ hσ
  rw [rot_outer, ha σ hσ]

lemma super_not_iw : (f.loc q).Fixed (I q) = ⊥ := by
  by_contra hi
  rcases (GLq.Spherical.i_iff (f.generic q)).mp hi with hk | ⟨χ,hst,-⟩
  · obtain ⟨_,_,hp,-⟩ := (GLq.Spherical.k_iff (f.generic q)).mp hk
    exact Classify.hasParam_not_super (f.generic q) (.inl hp) hs
  · exact Classify.hasParam_not_super (f.generic q) (.inr ⟨hst,rfl⟩) hs

include S h in
lemma super_not_unit (D : Definite {q}) :
    (D.transferOne f).Fixed (Dq.U q) = ⊥ := by
  by_contra hd
  exact (S.graph_nonzero h f D hd).1 (super_not_iw f hs)

end

/-- No-line criterion over ℂ. -/
lemma abs_of_no_line {G : Type*} [Group G] (R : GR G ℂ)
    (h : ∀ (v : Pair), v ≠ 0 → ¬ ∀ g, ∃ b : ℂ, (R g).val *ᵥ v = b • v) : R.AbsIrr := by
  let π := Rep.of (Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp R))
  have : Nontrivial π := inferInstanceAs (Nontrivial Pair)
  have : FiniteDimensional ℂ π := inferInstanceAs (FiniteDimensional ℂ Pair)
  have dim : Module.finrank ℂ π = 2 := by change Module.finrank ℂ (Fin 2 → ℂ) = 2; simp
  have hi : π.IsIrred := by
    refine Rep.IsIrred.mk fun W => ?_
    by_contra! hw
    have hdim : Module.finrank ℂ W.toSubmodule = 1 := by
      have h1 := Submodule.finrank_lt (show W.toSubmodule ≠ ⊤ from fun e =>
        hw.2 (le_antisymm le_top (show (⊤ : Submodule ℂ π) ≤ W.toSubmodule from e.ge)))
      have h2 : Module.finrank ℂ W.toSubmodule ≠ 0 := fun e =>
        hw.1 (bot_unique (Submodule.finrank_eq_zero.mp e).le)
      omega
    obtain ⟨v,hv,he⟩ := finrank_eq_one_iff'.mp hdim
    refine h v (fun e => hv (Subtype.ext e)) fun g => ?_
    obtain ⟨b,hb⟩ := he (W.rep.ρ g v)
    exact ⟨b,congrArg Subtype.val hb.symm⟩
  refine top_unique fun A _ => ?_
  let B : π →ₗ[ℂ] π := Matrix.toLinAlgEquiv' A
  have hc (e : π.Hom' π) (x) : B (e x) = e (B x) := by
    have : π.ρ.IsIrreducible := hi
    obtain ⟨c,rfl⟩ :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 e
    rw [Algebra.algebraMap_eq_smul_one]
    exact map_smul B c x
  obtain ⟨c,hc⟩ := hi.ss.density B hc ⊤
  have : A = Matrix.toLinAlgEquiv'.symm (π.ρ.asAlgebraHom c) := by
    rw [show π.ρ.asAlgebraHom c = B from LinearMap.ext fun x => hc x trivial]
    exact (Matrix.toLinAlgEquiv'.symm_apply_apply _).symm
  rw [this]
  clear hc this
  induction c using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of,
      show π.ρ g = Matrix.toLinAlgEquiv' (R g).val from rfl,
      Matrix.toLinAlgEquiv'.symm_apply_apply]
    exact Submodule.subset_span ⟨g,rfl⟩
  | add x y hx hy => rw [map_add,map_add]; exact add_mem hx hy
  | smul a x hx => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hx

/-- Inertia on a stable line is a smooth character via cyc. -/
lemma line_inertia [LocalKW] (h : q ≠ p) (R : GR (GQp q) ℂ)
    (hc : Continuous (R.map (ιp p).symm.toRingHom))
    {v : Pair} (hv : v ≠ 0) (hL : ∀ g, ∃ b : ℂ, (R g).val *ᵥ v = b • v) :
    ∃ μ : XI q, ∀ g ∈ inertia q, (R g).val *ᵥ v = μ (cyc q g) • v := by
  choose b hb using hL
  let B : GQp q →* ℂ := {
    toFun := b
    map_one' := smul_left_injective ℂ hv (by
      beta_reduce
      rw [← hb, map_one, Units.val_one, one_mulVec, one_smul])
    map_mul' x y := smul_left_injective ℂ hv (by
      beta_reduce
      rw [← hb, map_mul, Units.val_mul, ← mulVec_mulVec, hb, mulVec_smul, hb,
        mul_comm, mul_smul]) }
  let χ := ((ιp p).symm.toMonoidHom.comp B).toHomUnits
  have hcχ : Continuous (Units.val ∘ χ) := by
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! hh; exact hv (funext hh)
    have e : (Units.val ∘ χ) = fun g =>
        (∑ j, (ιp p).symm ((R g).val i j) * (ιp p).symm (v j)) * (ιp p).symm (v i)⁻¹ := by
      funext g
      simp_rw [← map_mul, ← map_sum, ← map_mul]
      change (ιp p).symm (b g) = (ιp p).symm (((R g).val *ᵥ v) i * _)
      rw [hb, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ hi]
    rw [e]
    exact (continuous_finsetSum _ (fun j _ => (GR.continuous_iff.mp hc i j).mul
      continuous_const)).mul continuous_const
  have : Continuous χ := Units.continuous_iff.mpr ⟨hcχ,by
    simp_rw [← map_inv]
    exact hcχ.comp continuous_inv⟩
  obtain ⟨θ,ht,he⟩ := exists_cyc_inertia_char this
  have : Finite (Set.range θ) := (finite_range_units h ht).to_subtype
  let μ := (ιp p).toMonoidHom.comp ((Units.coeHom _).comp θ)
  have hl : IsLocallyConstant μ := fun s =>
    (isOpen_discrete {x : Set.range θ | ιp p x.val.val ∈ s}).preimage ht.rangeFactorization
  refine ⟨⟨μ,hl⟩,fun g hg => ?_⟩
  change _ = ιp p (θ (cyc q g)).val • v
  rw [← he _ hg]
  change _ = ιp p ((ιp p).symm (b g)) • v
  rw [hb, RingEquiv.apply_symm_apply]

theorem super_irr [Kit] [LocalKW] (h : q ≠ p) (f : NF 0) (hs : Super (f.loc q)) :
    ((S.rho f).loc q).AbsIrr := by
  refine abs_of_no_line _ (fun v hv hL => ?_)
  obtain ⟨μ,hm⟩ := line_inertia h ((S.rho f).loc q)
    ((S.continuous f).comp continuous_loc) hv hL
  obtain ⟨f',hf',e,he⟩ := S.twist_local f μ
  suffices e v = 0 from hv (e.injective (this.trans (map_zero _).symm))
  apply S.super_not_fix f' h (super_transport hf' (Classify.super_twist hs _))
  intro σ hσ
  rw [he (art_label hσ), hm σ hσ, map_smul, ← mul_smul, byUnit_apply, label,
    ← uq_eq, up_uq, ← map_mul, inv_mul_cancel, map_one, one_smul]

/-! ## Tube contribution and definite transfer -/

section

variable {B : Type*} [Group B] {V W : Rep ℂ (GLq.K q × B)}

abbrev KS (V : Rep ℂ (GLq.K q × B)) :=
  Ksup (V.pull (MonoidHom.inl _ _))

lemma ks_map (F : V.Hom' W) : Set.MapsTo F (KS V) (KS W) :=
  fun _ hx => Ksup.map _ _ (F.pull (MonoidHom.inl _ _)) hx

lemma prod_act {C G : Type*} [Group C] [Group G] (U : Rep ℂ (C × G)) (c g x) :
    U.ρ (c,1) (U.ρ (1,g) x) = U.ρ (1,g) (U.ρ (c,1) x) := by
  simp [← Module.End.mul_apply, ← map_mul]

lemma ks_act {x} (hx : x ∈ KS V) (g) : V.ρ (1,g) x ∈ KS V :=
  Ksup.map' (V.pull (MonoidHom.inl _ _)) (V.pull (MonoidHom.inl _ _)) _
    (fun k _ => (prod_act V k g _).symm) hx

def KRoot (V : Rep ℂ (GLq.K q × B)) (g : B) (c : ℂ) : Prop :=
  ∃ x ∈ KS V, x ≠ 0 ∧ V.ρ (1,g) x = c • x

lemma kroot_micro (h : V.MicroInj W) {g c} (hr : KRoot V g c) : KRoot W g c := by
  obtain ⟨x,hx,hn,he⟩ := hr
  obtain ⟨F,hF⟩ := h (Submodule.span ℂ {x}) (by infer_instance)
  refine ⟨F x, ks_map F hx, fun e => hn (hF (Submodule.subset_span rfl)
    (Submodule.zero_mem _) (e.trans (map_zero _).symm)), ?_⟩
  rw [← F.map_ρ, he, map_smul]

lemma kroot_bij (F : V.Hom' W) (hF : Set.BijOn F (KS V) (KS W)) (g c) :
    KRoot V g c ↔ KRoot W g c := by
  constructor
  · rintro ⟨x,hx,hn,he⟩
    refine ⟨_,hF.mapsTo hx,fun e => hn (hF.injOn hx (Submodule.zero_mem _)
      (e.trans (map_zero _).symm)),?_⟩
    rw [← F.map_ρ, he, map_smul]
  · rintro ⟨y,hy,hn,he⟩
    obtain ⟨x,hx,rfl⟩ := hF.surjOn hy
    refine ⟨x,hx, fun e => hn (by rw [e,map_zero]), hF.injOn (ks_act hx _) ((KS V).smul_mem c hx) ?_⟩
    rw [F.map_ρ, he, map_smul]

end

section

variable {B : Type*} [Group B] {V W : Rep ℂ (GLAd.Away {q} × GLq.K q × B)}
  {σ : Rep ℂ (GLAd.Away {q})}

lemma ks_mult (hi : σ.IsIrred) (L : V.mult σ) :
    L ∈ KS (V.mult σ) ↔ ∀ x, L x ∈ Ksup (onK V) := by
  let v := (V.mult σ).pull (MonoidHom.inl _ _)
  constructor
  · exact fun h x => Ksup.map' v (onK V)
      (σ.evalHom (V.pull (MonoidHom.inl _ _)) x) (fun _ _ => rfl) h
  · have := hi.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (0 : σ)
    exact fun h => Ksup.reflect' v (onK V) (σ.evalHom (V.pull (MonoidHom.inl _ _)) x)
      (fun _ _ => rfl) (hi.eval_injective hx) (h x)

lemma bij_mult (hi : σ.IsIrred) (F : V.Hom' W)
    (hF : Set.BijOn F (Ksup (onK V)) (Ksup (onK W))) :
    Set.BijOn (Rep.multMap F (Rep.Hom'.id' σ)) (KS (V.mult σ)) (KS (W.mult σ)) := by
  refine ⟨ks_map _, fun L hL M hM e => DFunLike.ext _ _ fun x =>
    hF.injOn ((ks_mult hi L).mp hL x) ((ks_mult hi M).mp hM x) (DFunLike.congr_fun e x), ?_⟩
  intro L hL
  obtain ⟨M,hM,he⟩ := liftOn (F.pull (MonoidHom.inl _ _)) L (Ksup (onK V))
    (fun g _ hx => Ksup.map' (onK V) (onK V) _ (fun k x => prod_act V g (k,1) x) hx)
    hF.injOn (fun x => hF.surjOn ((ks_mult hi L).mp hL x))
  exact ⟨M,(ks_mult hi M).mpr hM,DFunLike.ext _ _ he⟩

end

variable [Kit] (h : q ≠ p) (f : NF 0)

lemma inertia_kroot {n g c} (hD : KRoot (MD p f q n) g c) :
    Root ((S.rho f).loc q g) c := by
  obtain ⟨L,-,hn,he⟩ := hD
  obtain ⟨a,ha,e⟩ := test_pair ((map_ne_zero_iff _ (S.recover_injective f q n)).mpr hn)
  exact Root.col.mpr ⟨a,ha,e _ _ (by rw [← S.recover_inertia, he, map_smul])⟩

include h in
lemma depth_kroot (n g c) :
    KRoot (MD p f q n) g c ↔ KRoot (MS p f q n) g c :=
  kroot_bij (tubeM h f n)
    (bij_mult (f.away_ai _).irred _ (Nearby.bij h n)) _ _

include h

lemma super_kroot (hs : Super (f.loc q)) (g : inertia q) (c : ℂ) :
    Root ((S.rho f).loc q g) c ↔ ∃ n, KRoot (MS p f q n) g c := by
  simp_rw [← depth_kroot h f]
  refine ⟨?_, fun ⟨_,hD⟩ => S.inertia_kroot f hD⟩
  intro hr
  obtain ⟨a,ha,he⟩ := Root.col.mp hr
  obtain ⟨v,hv,hn⟩ := exists_k f hs
  obtain ⟨n,-,hd⟩ := depth f q v
  obtain ⟨L,hL⟩ := S.exists_recover f q n (doub_fixed_outer f q hd a)
  refine ⟨n,L,?_,?_, S.recover_injective f q n ?_⟩
  · refine Ksup.reflect' ((MD p f q n).pull (MonoidHom.inl _ _))
      ((Doub f q).res' (GLq.K q)) (S.recover f q n)
      (fun k z => S.recover_act f q n z k) (S.recover_injective f q n) ?_
    rw [hL]
    exact outer_ksup f hv a
  · rintro rfl
    exact ha (outer_injective hn (by rw [← hL,map_zero,map_zero]))
  · rw [recover_inertia, map_smul, hL, rot_outer, he, map_smul]

include S in
lemma super_transfer (hs : Super (f.loc q)) (D : Definite {q}) :
    Nontrivial (D.transferOne f) ∧ (D.transferOne f).Fixed (Dq.U q) = ⊥ := by
  obtain ⟨_,hc⟩ := Root.exists' ((S.rho f).loc q ((1 : inertia q)))
  obtain ⟨n,x,-,hn,-⟩ := (S.super_kroot h f hs 1 _).mp hc
  exact ⟨(SSFGlue.stalks p q h n).support D f ⟨⟨x,0,hn⟩⟩, S.super_not_unit f h hs D⟩

omit [Kit] h in
lemma central_twist {π τ : Rep.{0} ℂ (GLq q)} {χ μ}
    (e : τ.IsEquiv (GLq.twist π μ)) (hc : IsCentral π χ) :
    IsCentral τ (μ ^ 2 * χ) := by
  obtain ⟨w⟩ := e
  intro u v
  apply w.injective
  rw [w.map_ρ, map_smul, GLq.twist_ρ, LinearMap.smul_apply, hc, G2.det_z, map_pow,
    SmChar.mul_apply, SmChar.pow_apply, mul_smul]

theorem super_congr (hs : Super (f.loc q)) (f' : NF 0) {μ : GLq.X q}
    (hu : iner q μ = 1) (he : (f'.loc q).IsEquiv (GLq.twist (f.loc q) μ))
    (g) (hg : g ∈ inertia q) :
    ((S.rho f).loc q).tr g = ((S.rho f').loc q).tr g := by
  have hs' := super_transport he (Classify.super_twist hs _)
  obtain ⟨c,hc⟩ := Root.exists' ((S.rho f').loc q g)
  obtain ⟨n,hn⟩ := (S.super_kroot h f' hs' ⟨g,hg⟩ c).mp hc
  refine Root.trace_eq ((S.super_kroot h f hs ⟨g,hg⟩ c).mpr
    ⟨n,kroot_micro ((SSFGlue.stalks p q h n).transfer hu he) hn⟩) hc ?_
  obtain ⟨χ,hχ,-⟩ := Classify.central_exists (f.generic q)
  change (((S.rho f).loc q).det g).val = (((S.rho f').loc q).det g).val
  rw [S.det_local h f hχ (art_label hg), S.det_local h f' (central_twist he hχ) (art_label hg),
    SmChar.mul_apply, SmChar.pow_apply, trivial_label hu, one_pow, one_mul]

end OAI.NumberTheory.Transcendence.Modularity.LLC.Spec

namespace OAI.NumberTheory.Transcendence.Modularity
open LLC

public theorem JLSurj.assemblyStep [Spec.Kit] : JLSurj where
  super {q} D {f} h := by
    obtain ⟨p,hp⟩ := exists_ne q
    obtain ⟨S⟩ := Spec.exists_spec p
    exact S.super_transfer hp.symm f h D

end OAI.NumberTheory.Transcendence.Modularity

/-! ## Assembly -/

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open Arith Matrix
open LLC
open scoped CScalar

namespace LLC.Spec

variable {p : Primes} (S : Spec p)

lemma attach [Kit] [LocalKW] : Attached₂ p S.rho where
  continuous f := S.continuous f
  odd := S.odd
  unram f _ h := S.good_unram h f
  trace_frob f _ h hg := (S.good_frob h f hg).1
  det_frob f _ h hg := (S.good_frob h f hg).2
  compat f _ h := {
    det := fun hc => S.det_local h f hc
    trace := by
      rintro α β (hp|⟨hst,rfl⟩) x g hg
      · exact S.trace_ps h f hp hg
      · exact S.trace_st h f hst hg }
  ps _ _ h _ _ hp := S.ps_finite h hp
  st f _ h _ ht := (S.st_law h f ht).line
  st_ram f _ h _ ht := (S.st_law h f ht).ram
  super f _ h := S.super_irr h f
  super_congr f f' _ h hs := S.super_congr h f hs f'

lemma change_of_map (α β : GR GQ ℂ) (ha : α.AbsIrr)
    (T : Pair →ₗ[ℂ] Pair) (w : Pair) (hw : T w ≠ 0)
    (he : ∀ σ v, T ((α σ).val *ᵥ v) = (β σ).val *ᵥ T v) :
    ∃ s : GL2, α.change s = β := by
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun v hv => ?_
    by_contra nev
    obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℂ nev
    apply hw
    have hker (A : Mat) : T (A *ᵥ v) = 0 := by
      have hmem : A ∈ Submodule.span ℂ (Set.range (fun σ => (α σ).val)) := ha.ge trivial
      induction hmem using Submodule.span_induction with
      | mem A hm =>
        obtain ⟨σ,rfl⟩ := hm
        rw [he,hv,mulVec_zero]
      | zero => simp
      | add _ _ _ _ hx hy => rw [add_mulVec,map_add,hx,hy,add_zero]
      | smul _ _ _ hx => rw [smul_mulVec,map_smul,hx,smul_zero]
    have ht := hker (Matrix.toLin'.symm (L.smulRight w))
    rw [← Matrix.toLin'_apply, LinearEquiv.apply_symm_apply,
      LinearMap.smulRight_apply, hL, one_smul] at ht
    exact ht
  have hu : IsUnit (Matrix.toLin'.symm T) := by
    rw [← mulVec_injective_iff_isUnit]
    intro x y e
    rw [← Matrix.toLin'_apply, ← Matrix.toLin'_apply, LinearEquiv.apply_symm_apply] at e
    exact hi e
  refine ⟨hu.unit, MonoidHom.ext fun σ => ?_⟩
  rw [GR.change_apply, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
  exact he σ x

lemma detect [Kit] (α : GR GQ ℂ) (ha : α.AbsIrr)
    (L : Pair →ₗ[ℂ] H p) (hn : L ≠ 0)
    (hc : ∀ σ v, L ((α σ).val *ᵥ v) = (H p).ρ (1,σ) (L v)) :
    ∃ f s, α.change s = S.rho f := by
  obtain ⟨v,f,i,h⟩ : ∃ v f i, S.proj f i (L v) ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext fun v => S.proj_ext fun f i => (h v f i).trans (map_zero _).symm)
  obtain ⟨r,hr⟩ := Module.Projective.exists_dual_eq_one ℂ h
  let T := LinearMap.pi (fun j => r ∘ₗ (S.proj f j).toLinearMap ∘ₗ L)
  refine ⟨f, change_of_map _ _ ha T v (fun e => one_ne_zero (hr.symm.trans (congrFun e i))) ?_⟩
  intro σ x
  funext k
  change r (S.proj f k (L _)) = _
  rw [hc,proj_gal,map_sum,mulVec,dotProduct]
  exact Finset.sum_congr rfl fun _ _ => map_smul r _ _

end LLC.Spec

open scoped LLC.Spec in
public theorem DelPar.assemblyStep [Spec.Kit] [LocalKW] : DelPar where
  exists_pair p :=
    let ⟨S⟩ := Spec.exists_spec p
    ⟨S.rho,S.pat,S.attach,S.supports,HasMazur.of_cmp Spec.Kit.res S.cmp⟩

open scoped LLC.Spec in
public theorem DelExtract.assemblyStep [Spec.Kit] : DelExtract where
  detect p m α ha L hn hc := by
    obtain ⟨S⟩ := Spec.exists_spec p
    obtain ⟨f,s,e⟩ := S.detect α ha (iH p m ∘ₗ L)
      (fun ez => hn (LinearMap.ext fun v => iH_injective p m
        ((LinearMap.congr_fun ez v).trans (map_zero _).symm))) (by
          intro σ v
          rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hc, gal_iH])
    refine ⟨f,fun q h hg => ?_⟩
    have he := S.good_frob h f hg
    rw [← e, GR.tr_change, GR.det_change] at he
    exact ⟨he.1.symm,he.2⟩

end OAI.NumberTheory.Transcendence.Modularity
