module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FSpec
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FArithmetic
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FMultiTransfer
import OAI.NumberTheory.Transcendence.Modularity.Aut.JLEval

/-! # Extraction from arithmetic stabilizers

Given Frobenius reciprocity decompositions along arithmetic
stabilizers (and approximations for stalks), deduce supersingular
glue from JL.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Representation JL
open Nat (Primes)
variable {q : Primes} {Γ : Subgroup (GLAd.Away {q})}

namespace Arithmetic

variable (A : Arithmetic Γ)

private lemma dense :
    DenseRange (fun p : A.D.Γ => p.1.2) := by
  let r := A.D.ramU q (by simp)
  have : DenseRange ((DR.atOne q) ∘ r) :=
    (DR.atOne q).surjective.denseRange.comp (A.D.ramU_dense q _) (DR.atOne q).continuous
  apply this.mono
  rintro _ ⟨d,rfl⟩
  exact ⟨⟨_,A.D.diag_mem d⟩, ((DR.atOne q).apply_symm_apply _).symm⟩

variable (f : NF 0)
private abbrev part := (A.D.transferOne f).pull A.ram
local notation "σ" => f.away (singleton q)

private lemma diagonal (g : Γ) :
    (g.1, DR.single (S := {q}) ⟨q,by simp⟩ (A.ram g)) ∈ A.D.Γ := by
  refine ⟨A.unit g,Prod.ext (A.away_unit g) ?_⟩
  exact ((DR.atOne q).apply_symm_apply _).symm

private def curried {G k : Type*} [Group G] [Field k]
    (V W : Rep k G) (i : V →ₗ[k] W →ₗ[k] k)
    (h : ∀ g v w, i (V.ρ g v) (W.ρ g w) = i v w) :
    IntertwiningMap V.ρ W.ρ.dual where
  toLinearMap := i
  isIntertwining' g := LinearMap.ext fun v => LinearMap.ext fun w => by
    have e := h g v (W.ρ g⁻¹ w)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at e
    exact e

private def evaluation :
    IntertwiningMap (A.part f).ρ ((σ).res' Γ).ρ.dual :=
  curried _ _ (B.atOne A.D.Γ σ) (fun g => B.atOne_action («σ» := σ) (A.diagonal g))

private lemma inj : Function.Injective (A.evaluation f) :=
  B.atOne_injective A.dense

private lemma liftInvariant (hs : (σ).IsSmooth)
    (U : Subgroup (Dq q)) (ho : IsOpen (U : Set (Dq q))) (le : U ≤ Dq.U q)
    (ℓ : Module.Dual ℂ σ)
    (hi : ∀ g : Γ, A.ram g ∈ U → ∀ x, ℓ ((σ).ρ g.1 x) = ℓ x) :
    ∃ m ∈ (A.D.transferOne f).Fixed U, A.evaluation f m = ℓ := by
  let i : Dq q →* DR {q} := DR.single ⟨q,by simp⟩
  unfold Definite.transferOne Definite.transferAt; rw [Rep.Fixed_pull]
  apply (B.exists_fixed_atOne_iff A.dense hs ((DR.atOne q).isOpenMap _ ho :
    IsOpen ((U.map i) : Set (DR {q}))) ℓ).mpr
  rintro g _ p ⟨d,hd,rfl⟩
  obtain ⟨a,e⟩ := p
  have e1 : A.D.away a = g := congrArg Prod.fst e
  have e2 : A.D.ramU q (by simp) a = d :=
    (congrArg (DR.atOne q).symm (congrArg Prod.snd e)).trans
      ((DR.atOne q).symm_apply_apply d)
  subst d
  obtain ⟨b,rfl⟩ := A.eq_unit a (le hd)
  rw [← e1, A.away_unit]
  exact hi b hd

private lemma criterion {G k : Type*} [Group G] [Field k]
    (V W : Rep k G) (i : IntertwiningMap V.ρ W.ρ.dual)
    (hi : Function.Injective i) (P : Submodule k V)
    (hf : ∀ v ∈ P, ∀ g, V.ρ g v = v)
    (lift : ∀ ℓ : Module.Dual k W, (∀ g x, ℓ (W.ρ g x) = ℓ x) → ∃ v ∈ P, i v = ℓ) :
    Nontrivial (W.Hom' (Rep.trivial k G k)) ↔ Nontrivial P := by
  let f (v : P) : W.Hom' (Rep.trivial k G k) :=
    { toLinearMap := i v
      isIntertwining' := fun g => LinearMap.ext (fun x => by
        have e := DFunLike.congr_fun (i.isIntertwining _ _ g⁻¹ v) x
        rw [hf _ v.2] at e
        change _ = i v (W.ρ g⁻¹⁻¹ x) at e
        rw [inv_inv] at e
        exact e.symm) }
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => Subtype.ext (hi (congrArg IntertwiningMap.toLinearMap e)),fun ℓ => ?_⟩
    obtain ⟨v,hv,h⟩ := lift ℓ.toLinearMap (ℓ.isIntertwining _ _)
    have e := DFunLike.congr_fun h
    exact ⟨⟨v,hv⟩,DFunLike.ext _ _ e⟩
  exact (Equiv.ofBijective _ bij).nontrivial_congr.symm

variable [JLSingle]

include A in
lemma functions (hs : (σ).IsSmooth) (D : Definite {q}) :
    Nontrivial (((σ).res' Γ).Hom' (Rep.trivial ℂ Γ ℂ)) ↔
      (D.transferOne f).Fixed (Dq.U q) ≠ ⊥ :=
  (criterion (A.part f) _ (A.evaluation f) (A.inj f)
    ((A.D.transferOne f).Fixed (Dq.U q))
    (fun _ hv g => (A.D.transferOne f).mem_Fixed.mp hv _ (A.ram_mem g))
    (fun _ h => A.liftInvariant f hs _ (Dq.open_U q) le_rfl _ (fun g _ => h g))).trans
    (((JLSingle.independent A.D D f).equiv.fixed _).toEquiv.nontrivial_congr.trans
      Submodule.nontrivial_iff_ne_bot)

private lemma reads (hs : (σ).IsSmooth) :
    Reads A.filtration (A.evaluation f) :=
  ⟨A.inj f, fun n =>
    ⟨(A.D.transferOne f).Fixed (Dq.filtration q n),
      (JLSingle.adm A.D f).finite _ (Dq.filtration_open q n),
      A.liftInvariant f hs _ (Dq.filtration_open q n) (Dq.filtration_le q n)⟩⟩

variable {H : Type*} [Group H] {V : Rep ℂ (Γ × H)}
  (P : Approx (fun n => (A.filtration n).map (MonoidHom.inl Γ H)) V)
include P

lemma support (hs : (σ).IsSmooth)
    (D : Definite {q}) [Subsingleton (D.transferOne f)] :
    Subsingleton (V.mult ((σ).res' Γ)) := by
  have : Subsingleton (A.part f) :=
    (JLSingle.independent A.D D f).equiv.injective.subsingleton
  exact P.mult_subsingleton (A.reads f hs)

lemma transfer (hs : (σ).IsSmooth)
    {g : NF 0} {χ : GLq.X q} (hu : GLq.iner q χ = 1)
    (he : (f.loc q).IsEquiv (GLq.twist (g.loc q) χ)) :
    (V.mult ((σ).res' Γ)).MicroInj (V.mult ((g.away {q}).res' Γ)) := by
  have e : (A.part f).IsEquiv (A.part g) :=
    (JLSingle.unit_equiv A.D A.D hu he).pull (A.ram.codRestrict _ A.ram_mem)
  exact P.mult_microInj (A.reads f hs) ((A.evaluation g).comp e.equiv.hom')
    ((A.inj g).comp e.equiv.injective)

end Arithmetic

variable [JLSingle] {ι : Type*}
  (hs : ∀ f : NF 0, (f.away {q}).IsSmooth)
  (Γ : ι → Subgroup (GLAd.Away {q})) (A : ∀ i, Arithmetic (Γ i))

include hs A in
theorem functionsGlue_of [Nonempty ι]
    (C : Rep ℂ (GLAd.Away {q}))
    (decomp : ∀ f : NF 0, Nonempty
      ((f.away {q}).Hom' C ≃ₗ[ℂ]
        ∀ i, ((f.away {q}).res' (Γ i)).Hom' (Rep.trivial ℂ (Γ i) ℂ))) :
    FunctionsGlue q C := by
  intro D f
  rw [(decomp f).some.toEquiv.nontrivial_congr]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ((A i).functions f (hs f) D).mp ⟨_,_,hi⟩
  · intro h
    have := fun i => ((A i).functions f (hs f) D).mpr h
    let := Classical.inhabited_of_nonempty (α := ι) inferInstance
    infer_instance

include hs in
theorem stalksGlue_of {H : Type*} [Group H]
    (S : Rep ℂ (GLAd.Away {q} × H))
    (V : ∀ i, Rep ℂ (Γ i × H))
    (p : ∀ i, Nonempty (Approx
      (fun n => ((A i).filtration n).map (MonoidHom.inl _ H)) (V i)))
    (decomp : ∀ f : NF 0, (S.mult (f.away {q})).IsEquiv
      (Rep.pi fun i => (V i).mult ((f.away {q}).res' (Γ i)))) :
    StalksGlue q S where
  support D f := by
    contrapose
    rw [not_nontrivial_iff_subsingleton, not_nontrivial_iff_subsingleton]
    intro _
    exact ⟨fun _ _ => (decomp f).equiv.injective (funext (fun i =>
      ((A i).support f (p i).some (hs f) D).allEq ..))⟩
  transfer {f g _} hu h := (decomp f).microInj.trans
    ((Rep.MicroInj.pi fun i => (A i).transfer f (p i).some (hs f) hu h).trans
      (decomp g).symm.microInj)

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
