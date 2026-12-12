module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Statement
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! # Applying lens specialization to sums of cohomologies -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim
open Groups Arith.Local

attribute [local instance] primeFact padicAlgebra

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {s : K →+* ℂ} {t : L →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]
variable {p : Nat.Primes} {ρ : Gal(L/K) →* GL n ℚ_[p]}
variable {eq : Prop}

private theorem represents {Y : SchFT K} {i : ℤ}
    {r : (Cell.single Y).Frames s i n} (ht : t.comp (algebraMap K L) = s)
    (hρ : ExactAt r p t ρ) : Represents r t p ρ := by
  have h : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s := by
    rw [Sp.map_pt, Sp.toRingHom_pt, ht]
  refine ⟨h, ?_⟩
  intro Z f pb
  have hf := Cell.Along.isCart_single _ f pb.w pb
  obtain ⟨b, hb, ρb⟩ := hρ _ _ hf h
  refine ⟨b, hb, fun τ => ?_⟩
  let σ := Sp.map τ.toRingHom
  have e : σ ≫ Sp.map (algebraMap K L) = Sp.map (algebraMap K L) := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext τ.commutes)
  have w : f ≫ Y.π = (Z.π ≫ σ) ≫ Sp.map (algebraMap K L) := by
    rw [Category.assoc, e, pb.w]
  let g := pb.lift _ _ w
  have hg : g ≫ Z.π = Z.π ≫ σ := pb.lift_snd ..
  have gf : g ≫ f = f := pb.lift_fst ..
  refine ⟨g, hg, gf, ?_⟩
  have : galoisAlong hf τ = Cell.Along.single _ g hg := by
    apply hf.comp_injective _ e
    simp only [Cell.Along.single_comp', gf]
    exact hf.lift_comp' _ _ e
  rw [ρb, this]

private theorem success [IsAlgClosure K L] (ht : t.comp (algebraMap K L) = s)
    (res : Restriction s L)
    {X : Lens s n} (hv : Valid X) (hc : eq → Compared X)
    {M : MHS n} (hm : X.HasMHS LI.hod M) (hr : Reads X p t ρ) (hcont : Continuous ρ) :
    Success eq M p ρ := by
  obtain ⟨u, sur, hu⟩ := res.2 t ht
  let f := (GeneralLinearGroup.map (stdEmb p)).comp ρ
  have hxf : (fun σ => X.T (.et p σ)) = f ∘ u :=
    funext fun σ => hr _ _ (hu σ)
  have df : DefinedOver ℚ_[p] (Set.range f) := by
    rintro σ hσ _ ⟨τ, rfl⟩
    have : IsRationalPoint ℚ_[p] (f τ) := isRationalPoint_gl_iff_range.mpr ⟨ρ τ, rfl⟩
    rw [this σ hσ]
    exact Set.mem_range_self τ
  have e : (Mono X p : Set (GL n ℂ)) = zClosureOver ℚ_[p] (Set.range f) := by
    rw [Mono, hxf, Set.range_comp, sur.range_eq, Set.image_univ, df.zClosureOver_eq]
    exact coe_zSubgroupClosure f.range
  have d : DefinedOver ℚ_[p] (Mono X p : Set (GL n ℂ)) := e.symm ▸ definedOver_zClosureOver
  have z : ZClosed (Mono X p : Set (GL n ℂ)) := zClosed_zSubgroupClosure _
  have le : M.mt ≤ zIdentityComponent (Mono X p) := hm.mt_eq ▸ hv.contained p
  have iff : eq → M.mt = zIdentityComponent (Mono X p) := fun h => hm.mt_eq ▸ hc h p
  refine ⟨hcont, hv.absolute _ L t ht ρ hr, _, _, e, rfl, z.zIdentityComponent,
    d.zIdentityComponent, le, iff, ?_⟩
  intro A _ _ _
  rw [← M.definedOver_mt.modelPoints_base_change ℚ_[p]]
  exact ⟨modelPoints_mono le, fun h => by rw [iff h]⟩

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {a : ι → Type} [∀ i, DecidableEq (a i)] [∀ i, Fintype (a i)]

omit [DecidableEq ι] [∀ i, DecidableEq (a i)] in
private lemma block_mem
    (W : Submodule ℂ ((Σ i, a i) → ℂ)) (U : ∀ i, Submodule ℂ (a i → ℂ))
    (hi : ∀ i, (U i).map (blockIn a ℂ i).mulVecLin ≤ W)
    (ho : ∀ i, W.map (blockOut a ℂ i).mulVecLin ≤ U i) (v) :
    v ∈ W ↔ ∀ i, (fun j => v ⟨i, j⟩) ∈ U i := by
  change _ ↔ ∀ i, v ∘ Sigma.mk i ∈ U i
  simp_rw [← blockOut_mulVec]
  refine ⟨fun hv i => ho i ⟨v, hv, rfl⟩, fun h => ?_⟩
  rw [← sum_blockIn_mulVec v]
  exact W.sum_mem fun i _ => hi i ⟨_, h i, rfl⟩

private lemma diagonal {X : ∀ i, Lens s (a i)}
    (ht : t.comp (algebraMap K L) = s) (res : Restriction s L)
    {ρ : ∀ i, Gal(L/K) →* GL (a i) ℚ_[p]}
    {q : Gal(L/K) →* GL (Σ i, a i) ℚ_[p]}
    (hr : ∀ i, Reads (X i) p t (ρ i))
    (hq : Reads (RSys.iSum X) p t q) (τ) :
    (q τ).val = blockDiagonal' (fun i => (ρ i τ).val) := by
  obtain ⟨u, sur, hu⟩ := res.2 t ht
  obtain ⟨σ, rfl⟩ := sur τ
  have e : GeneralLinearGroup.map (stdEmb p) (q (u σ)) =
      GeneralLinearGroup.map (stdEmb p) (glBlock (fun i => ρ i (u σ))) := by
    rw [← hq _ _ (hu σ), map_glBlock, RSys.iSum_T]
    exact congrArg _ (funext fun i => hr i σ _ (hu σ))
  ext i j
  exact (stdEmb p).injective (congrArg (fun g => g.val i j) e)

public theorem conclusions [CharZero K] (h : Assertions K)
    (all : eq → ∀ {n : Type} [DecidableEq n] [Fintype n] (X : Lens s n),
      Generated s X → Compared X) :
    Conclusions eq s := by
  intro ι _ _ a _ _ Y hs hp d r
  let X i := (r i).lens
  have hg (i) : Generated s (X i) := .of ⟨Y i, hs i, hp i, d i, r i, rfl⟩
  have gen := (Primitive s).tensorClosed_generate.iSum hg
  have hv := h.valid _ _ gen
  obtain ⟨M, hm⟩ := hv.mhs
  refine ⟨M, fun w v => ?_, fun w v => ?_, ?_⟩
  · rw [← hm.W_eq]
    exact block_mem _ _ (fun i => (RSys.isHom_blockIn X i).map_W_le LI.hod w)
      (fun i => (RSys.isHom_blockOut X i).map_W_le LI.hod w) _
  · rw [← hm.F_eq]
    exact block_mem _ _ (fun i => (RSys.isHom_blockIn X i).map_F_le LI.hod w)
      (fun i => (RSys.isHom_blockOut X i).map_F_le LI.hod w) _
  · intro L _ _ _ t ht p
    choose ρ hr _ using fun i => (h.valid _ _ (hg i)).reads p L t ht
    obtain ⟨σ, hσ, hc⟩ := hv.reads p L t ht
    exact ⟨ρ, σ,
      fun i => represents ht (h.exactAt (r i) _ L t ht (hr i)),
      diagonal ht (h.restriction s L) hr hσ,
      success ht (h.restriction s L) hv (fun e => all e _ gen) hm hσ hc⟩

private lemma sub {I : Type} {k : Type} {V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (b : Module.Basis I k V) : Subsingleton V ↔ IsEmpty I :=
  ⟨fun _ => ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩,
    fun _ => b.repr.injective.subsingleton⟩

public theorem same_zero [CharZero K] [Cell.Frames.Existence] (h : Assertions K)
    (s : K →+* ℂ) (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L]
    (Z : SchFT L) (f : Z.X ⟶ Y.X) (pb : IsPullback f Z.π Y.π (Sp.map (algebraMap K L)))
    (p : Nat.Primes) (d : ℤ) :
    Subsingleton ((Cell.single Y).HB (Sp.pt s) ℚ d) ↔
    Subsingleton ((Cell.single Z).ET p d) := by
  obtain ⟨_, ⟨r⟩⟩ := Cell.Frames.Existence.fin (Cell.single Y) s d
  have hv := h.valid s r.lens (.of ⟨Y, hs, hp, d, r, rfl⟩)
  obtain ⟨t, ht⟩ := (h.restriction s L).1
  obtain ⟨ρ, hr, _⟩ := hv.reads p L t ht
  obtain ⟨_, h⟩ := represents ht (h.exactAt r _ L t ht hr)
  obtain ⟨b, _⟩ := h Z f pb
  exact (sub r.b).trans (sub b).symm

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim
