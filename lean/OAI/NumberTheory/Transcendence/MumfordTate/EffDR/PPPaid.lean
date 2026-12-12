module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.PPDenom
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-!
# Paying for comparison

For effective denominator, suffice to produce truncated integral
witnesses, after common integer multiplier and passing to a resolution.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Module Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local

lemma dual_tensorCoeff {R A B M : Type*}
    [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup M] [Module R M]
    (f : Dual R M) (σ : A →ₐ[R] B) (x : A ⊗[R] M) :
    f.baseChange B (tensorCoeff σ x) = σ (f.baseChange A x) := by
  induction x with
  | tmul => simp
  | add => simp_all

namespace PP

variable (pp : PP) {p : ℕ} [Fact p.Prime]
  {X Y : Cell (SchFT (Qpbar p))} {i : ℤ}

def Paid (x : X.HD i) (r : ℕ) : Prop :=
  ∃ z, pp.trunc r x = pay r z

lemma Paid.antitone {x : X.HD i} {r s : ℕ} (h : pp.Paid x r)
    (e : s ≤ r) : pp.Paid x s := by
  have hsr : (s : ℕ∞) ≤ r := by exact_mod_cast e
  obtain ⟨z,hz⟩ := h
  unfold Paid
  rw [← trunc_lower pp hsr, hz, ← pay_lower]
  exact ⟨_,rfl⟩

lemma pay_bound {r : ℕ} (f : Dual ℚ_[p] (X.ET p i))
    (hf : ∀ z : X.ETZ p i, ‖f (1 ⊗ₜ[ℤ_[p]] z)‖ ≤ 1)
    (z : PC p r ⊗[ℤ_[p]] X.ETZ p i) :
    ‖f.baseChange (TC p r) (pay r z)‖ ≤ 1 := by
  induction z with
  | tmul =>
    rw [pay_tmul, Dual.baseChange_apply_tmul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (BT.norm_inc_le _)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

lemma paid_isDenomHere [pp.Core] (x : X.HD i) (r N : ℕ)
    (h : pp.Paid (N • x) r) :
    pp.IsDenomHere x r N := by
  intro f hf
  rw [full, dual_tensorCoeff, AlgHom.restrictScalars_apply, ← map_nsmul,
    BD.inc_mem, BPos.lattice_mem, map_nsmul,
    ← dual_tensorCoeff, ← map_nsmul]
  have add : pp p X i (N • x) = N • pp p X i x :=
    map_nsmul (show X.HD i →+ _ from ⟨⟨_,pp.zero⟩,pp.add⟩) _ _
  obtain ⟨z,hz⟩ := h
  rw [← map_nsmul, ← add, ← trunc, hz]
  exact pay_bound f hf z

private lemma bcBij (A) {R M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {f : M →ₗ[R] N} (hf : Bijective f) :
    Bijective (f.baseChange A) :=
  ((LinearEquiv.ofBijective f hf).baseChange R A _ _).bijective

lemma paid_of_pull [pp.Core] (f : Y ⟶ X)
    (hf : Bijective (Cell.pullETZX (SFT.forget _) p i f))
    {x : X.HD i} {r : ℕ}
    (h : pp.Paid (Cell.pullD i f x) r) : pp.Paid x r := by
  have rat : Bijective (Cell.pullETX (SFT.forget _) p i f) :=
    bcBij _ hf
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,rfl⟩ := (bcBij _ hf).2 y
  refine ⟨z,(bcBij _ rat).1 ?_⟩
  rwa [← trunc_pull, ← pay_pull]

end PP

lemma bijective_pullETZ_of_betti [ArtinKit] {K : Type} [Field K] [IsAlgClosed K]
    {s : (Sp K).pt ℂ} {X Y : Cell (SchFT K)} {i : ℤ} {f : Y ⟶ X}
    (hf : Bijective (Cell.pullB s ℤ i f)) (p : ℕ) [Fact p.Prime] :
    Bijective (Cell.pullETZX (SFT.forget _) p i f) := by
  refine (IsBC.iff_bijective_id _).mp ((X.isBaseChange_BETZ s p i).isBC.of_comp _ ?_)
  exact ((Y.isBaseChange_BETZ s p i).isBC.comp ((IsBC.iff_bijective_id _).mpr hf)).congr
    rfl (Cell.BETZ_pullB s p i f)

namespace PP

private lemma nonemptyQpbar (p : ℕ) [Fact p.Prime] :
    Nonempty ((Sp (Qpbar p)).pt ℂ) := by
  let := (stdEmb p).toAlgebra
  let e : Qpbar p →ₐ[ℚ_[p]] ℂ := IsAlgClosed.lift
  exact ⟨Sp.pt e.toRingHom⟩

variable [ArtinKit] {pp : PP} [pp.Core] {p : ℕ} [Fact p.Prime]
  {X A : Cell (SchFT ℚ)} {Y : Cell (SchFT (Qpbar p))}
  {u : ℚ →+* Qpbar p} {i : ℤ}

/-- Local criterion for denominator. It suffices to produce an
integral witness after (1) multiplying by N (2) passing to a resolution
inducing an isomorphism on integral Betti cohomology in this degree
(3) base changing the resolution along `u`. -/
lemma isDenom_via {s : (Sp ℚ).pt ℂ}
    {f : A ⟶ X} (hf : Bijective (Cell.pullB s ℤ i f))
    {g : Y.Along A (Sp.map u)} (hg : g.IsCart)
    {x : X.HD i} {r N : ℕ}
    (h : pp.Paid (g.pullD i (Cell.pullD i f (N • x))) r) :
    pp.IsDenomHere ((X.bc (Sp.map u)).pullD i x) r N := by
  obtain ⟨t⟩ := nonemptyQpbar p
  have e : (Sp.map u).pt t = s := Sp.ptEquiv.injective (Subsingleton.elim _ _)
  let k := g.rcomp f
  have hk : Bijective (Cell.pullB t ℤ i k.hom) := by
    apply (((X.isCart_bc _).bijective_pullB ℤ i e).of_comp_iff _).mp
    refine Eq.mpr (congrArg Bijective ?_) ((hg.bijective_pullB ℤ i e).comp hf)
    ext z
    rw [comp_apply, ← Cell.Along.pullB_lcomp, k.bc_fac, comp_apply]
    exact g.pullB_rcomp ℤ i e f z

  apply paid_isDenomHere
  rw [← map_nsmul]
  apply paid_of_pull pp k.hom (bijective_pullETZ_of_betti hk p)
  rw [← Cell.Along.pullD_lcomp, k.bc_fac, show k = g.rcomp f from rfl,
    Cell.Along.pullD_rcomp]
  exact h

end PP
end OAI.NumberTheory.Transcendence.Deep
