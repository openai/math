module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Newton
import OAI.NumberTheory.Langlands.Change
import OAI.NumberTheory.Langlands.HasRank.Spanning
import OAI.NumberTheory.Langlands.SpanMap
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Range
import OAI.NumberTheory.Langlands.WittVector.LocalRing
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
import OAI.NumberTheory.Langlands.Submodule

/-! # Realizing projective modules by rigidified lattices -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Realize
open AG Module

section algebra

variable {R S : Type} [CommRing R] [CommRing S]
  {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}

variable (σ : S →+* R)

lemma lift_proj (surj : Function.Surjective σ)
    (lift : ∀ (d) (a : Matrix (Fin d) (Fin d) R), a*a = a →
      ∃ b : Matrix (Fin d) (Fin d) S, b*b = b ∧ σ.mapMatrix b = a)
    (h : FiniteProjective R M) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module S N) (f : N →ₛₗ[σ] M),
      FiniteProjective S N ∧ IsBC f := by
  obtain ⟨d,i,p,e⟩ := h.exists_split_fin
  have pi (x : M) : p (i x) = x := DFunLike.congr_fun e x
  obtain ⟨b,hb,hσ⟩ := lift d (LinearMap.toMatrix' (i ∘ₗ p)) (by
    rw [← LinearMap.toMatrix'_comp]
    congr 1; exact LinearMap.ext fun x => congrArg i (pi _))
  let E := Matrix.toLin' b
  let F := latEntry (Fin d) σ
  have EE : E ∘ₗ E = E := by simp [E,← Matrix.toLin'_mul,hb]
  have FE x : F (E x) = i (p (F x)) := by
    change _ = (i ∘ₗ p) (F x)
    rw [← Matrix.toLin'_toMatrix' (i ∘ₗ p),← hσ]
    exact funext (σ.map_mulVec b x)
  have fixed (x : E.range) : E x = x := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy]
    exact DFunLike.congr_fun EE y
  let f : E.range →ₛₗ[σ] M := p.comp (F.comp E.range.subtype)
  refine ⟨_,_,_,f,?_,?_⟩
  · exact (FiniteProjective.of_instances S _).retract E.range.subtype E.rangeRestrict
      (LinearMap.ext fun x => Subtype.ext (fixed x))
  refine (isBC_latEntry ..).of_retract E.range.subtype i ?_
    ⟨E.rangeRestrict,fun x => Subtype.ext (fixed x)⟩ ?_
  · intro x; exact (FE x).symm.trans (congrArg F (fixed x))
  · apply top_unique
    intro x _
    choose y hy using fun j => surj (i x j)
    have hy : F y = i x := funext hy
    have ey : f (E.rangeRestrict y) = x := by
      change p (F (E y)) = _
      rw [FE,hy,pi,pi]
    rw [← ey]; exact mem_spanMap (Submodule.mem_top)


lemma rank_lift {N : Type} [AddCommGroup N] [Module S N] (hN : FiniteProjective S N)
    {f : N →ₛₗ[σ] M} (hf : IsBC f) (h : HasRank R M n)
    (surj : Function.Surjective σ) (unit : ∀ x, IsUnit (σ x) → IsUnit x) :
    HasRank S N n := by
  let := σ.toAlgebra
  have hr := h.equiv (IsBC.fromTensor hf).symm
  refine ⟨hN, ?_⟩
  cases hN
  have := Module.finitePresentation_of_projective S N
  intro q
  have neq : q.asIdeal.map σ ≠ ⊤ := by
    intro e
    obtain ⟨x,hx,h1⟩ := (Ideal.mem_map_iff_of_surjective σ surj).mp
      (show (1 : R) ∈ q.asIdeal.map σ from e.symm ▸ Submodule.mem_top)
    exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem hx (unit _ (by rw [h1]; exact isUnit_one)))
  obtain ⟨m,_,hm⟩ := Ideal.exists_le_maximal _ neq
  let r : PrimeSpectrum R := ⟨m,inferInstance⟩
  have sp : q ⤳ PrimeSpectrum.comap σ r :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (Ideal.map_le_iff_le_comap.mp hm)
  exact (sp.map (Module.isLocallyConstant_rankAtStalk (M := N)).continuous).eq.trans
    ((Module.rankAtStalk_baseChange ..).symm.trans (hr.rank r))

end algebra


lemma bc_span {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {f : M →ₛₗ[σ] N} {n : ℕ}
    (hm : HasRank R M n) (hn : HasRank S N n) (hf : spanMap f ⊤ = ⊤) :
    IsBC f := by
  let h := isBC_toChange σ M
  have hs := h.surjective_lift hf
  let e := LinearEquiv.ofBijective (h.lift f)
    ⟨(hm.baseChange h).injective_of_surjective hn hs, hs⟩
  convert (IsBC.equiv e).comp h using 1
  exact LinearMap.ext fun x => (h.lift_apply f x).symm

variable {p n : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [ZeroCast A p]
  {M : Type} [AddCommGroup M] [Module (WittVector p A) M]

open _root_.OAI.NumberTheory.Langlands.Witt

abbrev K (q : PrimeSpectrum A) := q.asIdeal.ResidueField
abbrev coeff (q : PrimeSpectrum A) :=
  (Ghost.eval q).comp (algebraMap (WittVector p A) (Ghost p A))

lemma coord (h : HasRank (WittVector p A) M n) (q : PrimeSpectrum A) :
    ∃ f : M →ₛₗ[coeff (p := p) q] (Fin n → Laurent p (K q)), IsBC f := by
  let σ := WittVector.map (p := p) (algebraMap A (K q))
  have := ZeroCast.algebra A (K q) p
  have := WittVector.isLocalRing p (K q)
  have h' := h.baseChange (isBC_toChange σ M)
  rw [← Nat.card_fin n] at h'
  obtain ⟨b⟩ := h'.local_basis
  have : RingHomCompTriple σ Laurent.of (coeff q) :=
    ⟨RingHom.ext fun x => (Ghost.eval_witt q x).symm⟩
  exact ⟨_, (isBC_latEntry (Fin n) Laurent.of).comp <|
    (IsBC.equiv b.equivFun).comp (isBC_toChange ..)⟩


lemma realization (h : HasRank (WittVector p A) M n) :
    ∃ f : Lat.Rep p n A M, IsBC f := by
  choose c hc using coord h
  let f : Lat.Rep p n A M := {
    toFun := fun x i => Ghost.mk (fun q => c q x i)
    map_add' := fun x y => funext fun i => Ghost.ext fun q => by
      simp
    map_smul' := fun a x => funext fun i => Ghost.ext fun q => by
      rw [Ghost.eval_mk,(c q).map_smulₛₗ,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,map_mul,Ghost.eval_mk]
      rfl }
  have eval (q) x i : Ghost.eval q (f x i) = c q x i := Ghost.eval_mk ..
  refine ⟨f,bc_span h (by simpa using HasRank.pi (Ghost p A) (Fin n)) ?_⟩
  apply top_unique
  intro x _
  obtain ⟨d,v,t,g⟩ := h.toFiniteProjective.exists_dual_basis
  have span (q) (y : Fin n → Laurent p (K q)) :
      ∃ a : Fin d → Laurent p (K q), y = ∑ i, a i • c q (v i) := by
    induction y using (hc q).inductionOn with
    | mem y =>
      refine ⟨fun i => coeff q (t i y), ?_⟩
      conv_lhs => rw [← g y,map_sum]
      exact Finset.sum_congr rfl fun _ _ => (c q).map_smulₛₗ ..
    | add _ _ u v =>
      obtain ⟨a,rfl⟩ := u; obtain ⟨b,rfl⟩ := v
      exact ⟨a+b,by simp [add_smul,Finset.sum_add_distrib]⟩
    | smul b _ u =>
      obtain ⟨a,rfl⟩ := u
      exact ⟨fun i => b * a i,by simp [Finset.smul_sum,mul_smul]⟩
  choose a ha using fun q => span q (fun i => Ghost.eval q (x i))
  have e : x = ∑ i, Ghost.mk (fun q => a q i) • f (v i) := by
    refine funext fun i => Ghost.ext fun q => ?_
    simpa [Finset.sum_apply, eval] using congrFun (ha q) i
  rw [e]
  exact Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (mem_spanMap Submodule.mem_top)


variable (p) [PerfectRing A p]

public lemma residue {V : Type} [AddCommGroup V] [Module A V]
    (h : HasRank A V n) :
    ∃ (L : Lat p n A)
      (f : L.sub →ₛₗ[WittVector.constantCoeff (p := p) (R := A)] V), IsBC f := by
  let σ : WittVector p A →+* A := WittVector.constantCoeff
  have s : Function.Surjective σ := fun x => ⟨WittVector.teichmuller p x,by simp [σ]⟩
  obtain ⟨N,_,_,g,hn,hg⟩ := lift_proj σ s
    (fun _ => Lat.lift_idempotent p) h.toFiniteProjective
  have r := rank_lift σ hn hg h s (fun _ => (WittVector.isUnit_iff_coeff_zero _).mpr)
  obtain ⟨f,hf⟩ := realization r
  exact ⟨Lat.ofRep r f hf,_,hg.comp (IsBC.equiv (Lat.ofRepEquiv r f hf).symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Realize
