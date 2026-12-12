module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Existence
public import OAI.NumberTheory.Transcendence.Curves.Cover.Frame
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
import Mathlib.RingTheory.Etale.Descent
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Riemann existence: descent

We mark finitely many points above rational bases, chosen so evaluations
give coordinates on a sufficiently large normalized piece (`W`). Topology
classifies covers with such markings by a finite set. Full faithfulness
transports this to algebra. For each pair of Galois conjugates getting the
same classification key, we thus have an isomorphism respecting markings.
These collectively give semilinear self-transformations of the original
cover; they preserve `W` and act through its marked coordinates.

The transformations have fixed field finite over the ground field (by
the key property). On the other hand the invariant subring spans the
cover (the pivot basis of `W` consists of invariants). So the invariant
subring realizes descent.
-/

@[expose] public section
noncomputable section

open Module

namespace OAI.NumberTheory.Transcendence.Curves


variable {K F V : Type*} [Field K] [Field F] [Algebra F K]

theorem li_invariants [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    {S I : Type*} (g : S → K →+* K)
    (hg : ∀ x, (∀ s, g s x = x) → x ∈ Set.range (algebraMap F K))
    (f : ∀ s, V →ₛₗ[g s] V)
    (v : I → V) (hv : ∀ s i, f s (v i) = v i)
    (h : LinearIndependent F v) : LinearIndependent K v := by
  rw [linearIndependent_iff_finset_linearIndependent] at h ⊢
  intro t
  let P : Submodule K (t → K) := {
    carrier := {a | ∑ i : t, a i • v i = 0}
    zero_mem' := by simp
    add_mem' := by simp [add_smul, Finset.sum_add_distrib]; intros; simp [*]
    smul_mem' := by simp [mul_smul, ← Finset.smul_sum]; intros; simp [*] }
  have hs := span_fixed_coordinates g
    (fun i => (LinearMap.proj i).comp P.subtype)
    (fun x hx => Subtype.ext (funext hx)) (by
      rintro s ⟨a,ha⟩
      refine ⟨⟨fun i => g s (a i), ?_⟩, fun _ => rfl⟩
      change ∑ i : t, a i • v i = 0 at ha
      simpa [map_sum,hv] using! congrArg (f s) ha)
  have h0 : (⊤ : Submodule K P) ≤ ⊥ := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro ⟨a,ha⟩ hfix
    choose b hb using fun i => hg (a i) (fun s => hfix s i)
    have hu : ∑ i : t, b i • v i = 0 := by
      simp_rw [← IsScalarTower.algebraMap_smul K (b _), hb]
      exact ha
    refine Submodule.mem_bot _ |>.mpr (Subtype.ext (funext fun i => ?_))
    show a i = 0
    rw [← hb, Fintype.linearIndependent_iff.mp (h t) b hu i, map_zero]
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  have he : (⟨a,ha⟩ : P) = 0 := (Submodule.mem_bot _).mp (h0 trivial)
  exact congrArg (fun x => x.val i) he

variable {k : Type} [Field k] [Algebra k ℂ]

/-- The common-values field of a finite partition of Galois is finite. -/
theorem finite_field_keys {I : Type} [Finite I] (key : (ℂ ≃ₐ[k] ℂ) → I)
    (E : IntermediateField k ℂ)
    (h : ∀ σ τ, key σ = key τ → ∀ x ∈ E, σ x = τ x) : FiniteDimensional k E := by
  let G := ℂ ≃ₐ[k] ℂ
  let g (σ : G) : ℂ →+* ℂ := σ.toAlgHom.toRingHom
  have : CharZero k := CharZero.of_module ℂ
  let f (σ : G) : (G → ℂ) →ₛₗ[g σ] (G → ℂ) := {
    toFun v τ := σ (v (σ⁻¹ * τ))
    map_add' _ _ := funext fun _ => map_add σ _ _
    map_smul' _ _ := funext fun _ => map_mul σ _ _ }
  let b := Free.chooseBasis k E
  let v : E →ₗ[k] (G → ℂ) :=
    LinearMap.pi fun σ => σ.toLinearMap.comp E.val.toLinearMap
  have hv σ x : f σ (v x) = v x := funext fun τ => σ.apply_symm_apply (τ x)
  have vi : Function.Injective v := fun _ _ e => Subtype.ext (congrFun e 1)
  have ht := li_invariants g (fun x => (Fields.fixed_iff k x).mp) f
    _ (fun σ i => hv σ (b i)) (b.linearIndependent.map' v (LinearMap.ker_eq_bot.mpr vi))
  let u (x : E) (i : I) : ℂ := Function.invFun key i x
  let T : (I → ℂ) →ₗ[ℂ] G → ℂ := LinearMap.pi fun σ => LinearMap.proj (key σ)
  have hu (x : E) : T (u x) = v x :=
    funext fun σ => h _ σ (Function.invFun_eq ⟨σ,rfl⟩) _ x.property
  simp_rw [← hu] at ht
  have : LinearIndependent ℂ (fun i => u (b i)) := .of_comp T ht
  have := this.finite
  exact Module.Finite.of_basis b

namespace Cover

variable {L : Line k} {M : Line ℂ}

open scoped TensorProduct in
lemma descend_algebra (e : Line.Change (algebraMap k ℂ) L M)
    {D : Type} [CommRing D] [Algebra L.R D] [Algebra k D] [IsScalarTower k L.R D]
    {A : Cover M} (f : D →+* A) (hf : IsChange (algebraMap k ℂ) f)
    (he : ∀ r, f (algebraMap L.R D r) = algebraMap M.R A (e.hom r)) :
    ∃ B : Cover L, Nonempty (Change (algebraMap k ℂ) B A) := by
  let := e.hom.toAlgebra
  have hc : IsChange (algebraMap L.R M.R) f := e.isChange.of_vertical hf he
  have hb : IsChange (algebraMap k L.R) (algebraMap ℂ M.R) := isChange_base e
  have : Module.Free L.R M.R := Module.Free.of_basis (hb.basis (Free.chooseBasis k ℂ))
  have : Module.Finite M.R (M.R ⊗[L.R] D) :=
    .equiv hc.tensorEquiv.symm.toLinearEquiv
  have : Algebra.Etale M.R (M.R ⊗[L.R] D) := .of_equiv hc.tensorEquiv.symm
  have : Module.Finite L.R D := .of_finite_tensorProduct_of_faithfullyFlat M.R
  have : Algebra.Etale L.R D := .of_etale_tensorProduct_of_faithfullyFlat M.R
  exact ⟨Cover.ofRing L D, ⟨⟨f,e,hc⟩⟩⟩

lemma descend_invariants (e : Line.Change (algebraMap k ℂ) L M)
    (A : Cover M) {S : Type*} (g : S → ℂ →+* ℂ)
    (hg : ∀ x, (∀ s, g s x = x) ↔ x ∈ Set.range (algebraMap k ℂ))
    (t : ∀ s, Change (g s) A A)
    (hs : Submodule.span M.R {x | ∀ s, t s x = x} = ⊤) :
    ∃ B : Cover L, Nonempty (Change (algebraMap k ℂ) B A) := by
  let := Algebra.compHom A e.hom
  let := Algebra.compHom A (algebraMap k ℂ)
  have : IsScalarTower k ℂ A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k L.R A :=
    .of_algebraMap_eq fun x => by
      change algebraMap ℂ A _ = algebraMap M.R A (e.hom _)
      rw [e.hom_base, ← IsScalarTower.algebraMap_apply ℂ M.R]
  let D : Subalgebra L.R A := {
    carrier := {x | ∀ s, t s x = x}
    add_mem' := fun hx hy s => by rw [map_add,hx s,hy s]
    mul_mem' := fun hx hy s => by rw [map_mul,hx s,hy s]
    algebraMap_mem' := fun r s => by
      have h : (t s).line.hom.comp e.hom = e.hom :=
        L.hom_ext (fun x => by simp [(hg _).mpr ⟨x,rfl⟩]) (by simp)
      exact ((t s).map_L _).trans (congrArg _ (DFunLike.congr_fun h r)) }
  let b := Free.chooseBasis k D
  let v := D.val.toLinearMap.restrictScalars k
  have hi : LinearIndependent ℂ (v ∘ b) :=
    li_invariants g (fun x => (hg x).mp) (fun s => (t s).isBC.linearMap)
      _ (fun s i => (b i).property s) (b.linearIndependent.map' v
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  let P := Submodule.span ℂ (Set.range (v ∘ b))
  have hD : ∀ x : D, v x ∈ P := by
    have h : (⊤ : Submodule k D) ≤ Submodule.comap v (P.restrictScalars k) := by
      rw [← b.span_eq]
      exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩)
    exact fun _ => h trivial
  have hp : ⊤ ≤ P := by
    intro x hx; clear hx
    have hx := hs.ge (Set.mem_univ x)
    suffices ∀ r : M.R, r • x ∈ P by simpa using this 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => exact fun r => by rw [smul_add]; exact P.add_mem (hx r) (hy r)
    | smul _ _ _ hx => exact fun r => by rw [smul_smul]; exact hx _
    | mem x hx =>
      intro r
      induction r using e.isChange.induction with
      | add _ _ hr hs => rw [add_smul]; exact P.add_mem hr hs
      | smul c r =>
        rw [smul_assoc]
        apply P.smul_mem
        have he : v (r • (⟨x,hx⟩ : D)) = e.hom r • x := by
          rw [Algebra.smul_def, Algebra.smul_def]
          rfl
        exact he ▸ hD _
  let w : D →ₛₗ[algebraMap k ℂ] A :=
    { toFun := v
      map_add' := map_add v
      map_smul' := fun c x => by rw [map_smul, IsScalarTower.algebraMap_smul] }
  refine descend_algebra e D.val.toRingHom (IsBC.isChange ?_) (fun _ => rfl)
  exact IsBC.of_basis b (.mk hi hp) w fun i => by rw [Basis.coe_mk]; rfl

end Cover

lemma finite_marked_keys [FreeLine] {S : Finset ℂ} {G J : Type} [Finite J]
    {X : G → Type} [∀ i, TopologicalSpace (X i)]
    (p : ∀ i, X i → U S) (hp : ∀ i, FinCovering (p i))
    (d : ℕ) (hd : ∀ i x, Nat.card (Pfiber (p i) x) = d)
    (y : J → U S) (q : ∀ i, J → X i) (hq : ∀ i j, p i (q i j) = y j) :
    ∃ I : Type, Finite I ∧ ∃ key : G → I, ∀ i k, key i = key k →
      ∃ f : X i ≃ₜ X k, (∀ x, p k (f x) = p i x) ∧ ∀ j, f (q i j) = q k j := by
  classical
  obtain ⟨b⟩ := FreeLine.basis_U S
  let x := toU S 0
  let t i := Covering.action (hp i).covering
  let e i : Pfiber (p i) x ≃ Fin d :=
    have := (hp i).finite x
    letI := Fintype.ofFinite (Pfiber (p i) x)
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hd])
  let ρ i := (Equiv.permCongrHom (e i)).toMonoidHom.comp ((t i).loops x)
  let m i j : Pfiber (p i) (y j) := ⟨q i j,hq i j⟩
  let label i j := e i ((t i).act (direct _ _) (m i j))
  refine ⟨_, ?_, fun i => (fun s => ρ i (b.gen x s), label i), ?_⟩
  · infer_instance
  intro i k hik
  have he : ρ i = ρ k := b.hom_ext (congrFun (congrArg Prod.fst hik))
  let w := (e i).trans (e k).symm
  obtain ⟨a,ha⟩ := (t i).isoOfLoops (t k) w (by
    intro γ z
    have h := DFunLike.congr_fun (DFunLike.congr_fun he γ) (e i z)
    change e i ((t i).act γ ((e i).symm (e i z))) = e k ((t k).act γ (w z)) at h
    rw [(e i).symm_apply_apply] at h
    exact ((e k).eq_symm_apply).mpr h.symm)
  obtain ⟨f, hf, hf'⟩ := Covering.exists_homeo (hp i).covering (hp k).covering a
  refine ⟨f,hf, fun j => (hf' _ (m i j)).trans (congrArg Subtype.val (show _ = m k j from ?_))⟩
  change a.e _ (m i j) = m k j
  apply ((t k).act (direct _ x)).injective
  rw [a.commutes, ha]
  exact (e k).symm_apply_eq.mpr (congrFun (congrArg Prod.snd hik) j)

namespace Cover

local notation "G" => ℂ ≃ₐ[k] ℂ
local notation "ι" => RingHom.id ℂ

abbrev AutHom (σ : G) : ℂ →+* ℂ := σ.toAlgHom.toRingHom

variable {M : Line ℂ}

lemma twist_point {A B : Cover M} {σ : G} (t : Change (AutHom σ) A B) (x : A.Pt ι) :
    ∃ y : B.Pt ι, ∀ a, y (t a) = σ (x a) :=
  ⟨(t.pt ι).symm (x.map (AutHom σ)), t.pt_symm_apply ι _⟩

lemma twist_keys [FreeLine] (L : Line k) (e : Line.Change (algebraMap k ℂ) L M)
    (A : Cover M) {J : Type} [Finite J] (x : J → A.Pt ι)
    (hx : ∀ j, A.z (x j) ∈ Set.range (algebraMap k ℂ)) :
    ∃ I : Type, Finite I ∧ ∃ key : G → I, ∀ σ τ, key σ = key τ →
      ∃ t : Change (AutHom (τ⁻¹ * σ)) A A, ∀ j a, x j (t a) = (τ⁻¹ * σ) (x j a) := by
  let d (σ : G) := e.of_factor e (AutHom σ) (DFunLike.ext _ _ σ.commutes)
  let B σ := A.mapTo (d σ)
  let u σ : Change _ A (B σ) := A.changeTo (d σ)
  choose q hq using fun σ j => twist_point (u σ) (x j)
  obtain ⟨I,hI,key,h⟩ := finite_marked_keys (fun σ => (B σ).proj ι)
    (fun σ => (B σ).proj_finCovering ι) A.deg
    (fun σ z => ((B σ).card_fiber_proj ..).trans (u σ).deg)
    (fun j => A.proj ι (x j)) q (by
      intro σ j
      apply Subtype.ext
      change q σ j (B σ).t = x j A.t
      obtain ⟨a,ha : _ = x j A.t⟩ := hx j
      rw [← (u σ).map_t, hq, ← ha, AlgEquiv.commutes])
  refine ⟨I,hI,key,fun σ τ hστ => ?_⟩
  obtain ⟨f,hz,hq'⟩ := h τ σ hστ.symm
  obtain ⟨v,hv⟩ := exists_equiv_of_full f (fun z => congrArg Subtype.val (hz z))
    fun g hg hg' => (existsUnique_pull g hg hg').exists
  let w := (u τ).ofFactor (Change.id A) (AutHom τ⁻¹)
    (DFunLike.ext _ _ τ.symm_apply_apply)
  refine ⟨w.comp ((Change.ofEquiv v).comp (u σ)), fun j a => ?_⟩
  change x j (w (v (u σ a))) = τ.symm (σ (x j a))
  have hw b : x j (w b) = τ.symm (q τ j b) := by
    obtain ⟨r,rfl⟩ := (u τ).surjective τ.surjective b
    unfold w
    rw [Change.ofFactor_apply, hq τ j r, τ.symm_apply_apply]; rfl
  rw [hw, ← hq, ← hq', ← hv]
  rfl

theorem descend_finite [FreeLine] (L : Line k)
    (e : Line.Change (algebraMap k ℂ) L M) (A : Cover M) :
    ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧
      ∃ B : Cover (L.map (algebraMap k E)), Nonempty (Change (algebraMap E ℂ) B A) := by
  classical
  have : CharZero k := CharZero.of_module ℂ
  let n : ℤ := (Finset.univ.sup A.frame.wt : ℕ)
  let X := {p : A.Pt ι // A.z p ∈ Set.range (algebraMap k ℂ)}
  let f (p : X) : Module.Dual ℂ (A.W n) := {
    toFun a := p.val a.val
    map_add' _ _ := map_add _ _ _
    map_smul' c a := by
      change p.val (c • a.val) = c * _
      rw [Algebra.smul_def, map_mul, Sol.commutes]; rfl }
  have := A.finite_W n
  obtain ⟨b,x,hb⟩ := exists_basis_pivot f (fun a h => Subtype.ext (by
    refine A.eq_of_eval ι (Set.infinite_range_of_injective (algebraMap k ℂ).injective) ?_
    intro p hp
    exact (h ⟨p,hp⟩).trans (map_zero p).symm))
  change ∀ a i, b.repr a i = (x i).val a.val at hb
  obtain ⟨I,hI,key,h⟩ := twist_keys L e A (fun j => (x j).val) (fun j => (x j).property)
  let S := {p : (G) × (G) // key p.1 = key p.2}
  let g (s : S) := s.val.2⁻¹ * s.val.1
  choose t ht using (fun s : S => h _ _ s.property)
  let E : IntermediateField k ℂ := {
    carrier := {z | ∀ s, g s z = z}
    add_mem' := fun ha hb s => by rw [map_add,ha s,hb s]
    mul_mem' := fun ha hb s => by rw [map_mul,ha s,hb s]
    algebraMap_mem' := fun x s => (g s).commutes x
    inv_mem' := fun _ ha s => by rw [map_inv₀,ha s] }
  refine ⟨E,finite_field_keys key E (fun σ τ he z hz => ?_), ?_⟩
  · have h : τ.symm (σ z) = z := hz ⟨⟨σ,τ⟩,he⟩
    rw [← τ.apply_symm_apply (σ z), h]
  refine descend_invariants ((L.change _).of_factor e (algebraMap E ℂ) rfl)
    A (fun s => AutHom (g s)) (fun z => ⟨fun h => ⟨⟨z,h⟩,rfl⟩, by
      rintro ⟨z,rfl⟩; exact z.property⟩) t ?_
  have inv i s : t s (b i).val = (b i).val := by
    have he : (⟨_, (t s).W_iff.mpr (b i).property⟩ : A.W n) = b i := by
      apply b.repr.injective
      ext j
      rw [hb, ht, ← hb]
      simp [Finsupp.single_apply]
    exact congrArg Subtype.val he
  let P := Submodule.span M.R {a | ∀ s, t s a = a}
  have hsub : (⊤ : Submodule ℂ (A.W n)) ≤
      Submodule.comap (A.W n).subtype (P.restrictScalars ℂ) := by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact show (b i).val ∈ P from Submodule.subset_span (inv i)
  apply top_unique
  rw [← A.frame.toBasis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have hw : (A.frame.wt i : ℤ) ≤ n :=
    Int.ofNat_le.mpr (Finset.le_sup (f := A.frame.wt) (Finset.mem_univ i))
  exact hsub (show (⟨_,A.W_mono hw (A.frame.mem_W i)⟩ : A.W n) ∈ (⊤ : Submodule ℂ _) from trivial)

end Cover

theorem Cover.RET.assemblyStep [FreeLine] (hs : Kernel.SeparatorClaim.{0}) : Cover.RET where
  full := Cover.existsUnique_pull
  ess_surj_finite {F} _ _ L {X} _ p hp hf := by
    let M := L.map (algebraMap F ℂ)
    have h : L.poles (algebraMap F ℂ) = M.poles (RingHom.id ℂ) := (L.poles_map (algebraMap F ℂ) (RingHom.id ℂ)).symm
    revert p
    rw [h]
    intro p hp hf
    obtain ⟨A,f,hf⟩ := Realization.exists_cover_complex M hs p ⟨hp,hf⟩
    obtain ⟨E,hE,B,⟨t⟩⟩ := A.descend_finite L (L.change _)
    exact ⟨E,hE,B,f.trans (t.homeo rfl),fun x => (t.z_homeo rfl _).trans (hf x)⟩

end OAI.NumberTheory.Transcendence.Curves
