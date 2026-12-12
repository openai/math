module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank
public import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Nakayama

/-!
# Fractions and graded comparisons

Linear algebra for the absolute period isomorphism (paper 1).
Given a filtered map `P` from a filtered vector space (`D`, de Rham)
to an `R`-module (`U`, extended scalars of étale), we form the leading
map by dividing on each filtration piece by the corresponding power
of a parameter `t` (application: Fontaine's).

For both domain and codomain of this leading map it is convenient to
use a single auxiliary space (`H`, complex Betti) over a residue field.
On the codomain side, this is the specialization of `U`. On the domain
side, it is an extension of `D`, equipped with a splitting (application:
Deligne splitting of the Hodge filtration). Thus we get an endomorphism
of `H`.

This construction is natural and compatible with products provided all
data (splitting included) are likewise. Finally we deduce that `P`
strictly generates the target if our endomorphism is invertible.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

variable {K R k : Type*} [Field K] [CommRing R] [Field k]


public structure LeadingData (ι : K →+* R) (π : R →+* k) (t : R)
    (D U H : Type*) [AddCommGroup D] [Module K D]
    [AddCommGroup U] [Module R U] [AddCommGroup H] [Module k H] where
  P : D →ₛₗ[ι] U
  a : D → H
  s : U → H
  a_bc : IsBC (π.comp ι) a
  s_bc : IsBC π s
  F : ℕ → Submodule K D
  S : ℕ → Submodule k H
  sub_span i : S i ≤ Submodule.span k (a '' (F i))
  internal : DirectSum.IsInternal S
  filtered i : ∀ x ∈ F i, ∃ y : U, P x = t ^ i • y
  regular : IsSMulRegular U t

namespace LeadingData

variable {D U H : Type*} [AddCommGroup D] [Module K D]
  [AddCommGroup U] [Module R U] [AddCommGroup H] [Module k H]
  {ι : K →+* R} {π : R →+* k} {t : R}
  (L : LeadingData ι π t D U H)

private theorem exists_step (i : ℕ) :
    ∃ f : H →ₗ[k] H, ∀ x ∈ L.F i, ∀ y : U, L.P x = t ^ i • y → f (L.a x) = L.s y := by
  obtain ⟨r, hr⟩ := (LinearMap.id : L.F i →ₗ[K] L.F i).exists_extend
  have hproj x (hx : x ∈ L.F i) : (r x).1 = x := congrArg Subtype.val (DFunLike.congr_fun hr ⟨x,hx⟩)
  choose b hb using fun x => L.filtered i _ (r x).2
  let g : D →ₛₗ[π.comp ι] H := {
    toFun := fun x => L.s (b x)
    map_add' := by
      intro x y
      rw [← L.s_bc.map_add]; congr 1
      apply L.regular.pow i; beta_reduce
      rw [smul_add, ← hb, ← hb, ← hb, map_add, Submodule.coe_add, map_add]
    map_smul' := by
      intro c x
      rw [RingHom.comp_apply, ← L.s_bc.map_smul]; congr 1
      apply L.regular.pow i; beta_reduce
      rw [smul_comm, ← hb, ← hb, map_smul, Submodule.coe_smul_of_tower, L.P.map_smulₛₗ]
  }
  obtain ⟨f, hf⟩ := L.a_bc.exists_lift g
  refine ⟨f, fun x hx y he => (hf x).trans (congrArg L.s ?_)⟩
  apply L.regular.pow i; beta_reduce
  rw [← hb, hproj x hx, he]

private def step (i : ℕ) : H →ₗ[k] H := (L.exists_step i).choose

private lemma step_eq {i} {x : D} {y : U} (hx : x ∈ L.F i) (he : L.P x = t ^ i • y) :
    L.step i (L.a x) = L.s y :=
  (L.exists_step i).choose_spec x hx y he

private def iso := LinearEquiv.ofBijective (DirectSum.coeLinearMap L.S) L.internal

/-- Leading endomorphism defined by dividing and specializing on each summand `S i`. -/
public def lead : H →ₗ[k] H :=
  (DirectSum.toModule k ℕ H fun i => (L.step i).comp (L.S i).subtype).comp L.iso.symm.toLinearMap

private lemma lead_of_mem {i} {x : H} (hx : x ∈ L.S i) : L.lead x = L.step i x := by
  let y : L.S i := ⟨x,hx⟩
  have h : L.iso.symm x = DirectSum.of (fun i => L.S i) i y := by
    apply L.iso.injective
    rw [LinearEquiv.apply_symm_apply]
    change x = (DirectSum.coeLinearMap L.S) _
    simp [y]
  simp [lead, h]
  exact DirectSum.toModule_lof ..

public lemma lead_eval {i} {x : D} {y : U}
    (hx : x ∈ L.F i) (ha : L.a x ∈ L.S i) (he : L.P x = t ^ i • y) :
    L.lead (L.a x) = L.s y := by
  rw [L.lead_of_mem ha, L.step_eq hx he]

@[elab_as_elim]
private lemma split_induction {motive : H → Prop} (x : H)
    (mem : ∀ i, ∀ y ∈ L.S i, motive y) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x :=
  Submodule.iSup_induction _ (motive := motive) (by rw [L.internal.submodule_iSup_eq_top]; trivial) mem zero add

variable {D' U' H' : Type*} [AddCommGroup D'] [Module K D']
  [AddCommGroup U'] [Module R U'] [AddCommGroup H'] [Module k H']
  (M : LeadingData ι π t D' U' H')

public lemma natural
    (h : H →ₗ[k] H') (d : D → D') (u : U →ₗ[R] U')
    (ha : ∀ x, h (L.a x) = M.a (d x)) (hp : ∀ x, u (L.P x) = M.P (d x))
    (hs : ∀ y, h (L.s y) = M.s (u y))
    (hd : ∀ i, ∀ x ∈ L.F i, d x ∈ M.F i)
    (hh : ∀ i, ∀ x ∈ L.S i, h x ∈ M.S i)
    (x : H) : M.lead (h x) = h (L.lead x) := by
  induction x using L.split_induction with
  | zero => simp
  | add => simp [*]
  | mem i x hx =>
    rw [M.lead_of_mem (hh i x hx), L.lead_of_mem hx]
    replace hx := L.sub_span i hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add => simp [*]
    | smul => simp [*]
    | mem x hx =>
      obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨y,hy⟩ := L.filtered i x hx
      rw [ha, L.step_eq hx hy, hs]
      refine M.step_eq (hd i x hx) ?_
      rw [← hp, hy, map_smul]

variable {D'' U'' H'' : Type*} [AddCommGroup D''] [Module K D'']
  [AddCommGroup U''] [Module R U''] [AddCommGroup H''] [Module k H'']
  (N : LeadingData ι π t D'' U'' H'')

public lemma bilinear
    (h : H →ₗ[k] H' →ₗ[k] H'') (d : D → D' → D'') (u : U →ₗ[R] U' →ₗ[R] U'')
    (ha : ∀ x y, h (L.a x) (M.a y) = N.a (d x y))
    (hp : ∀ x y, u (L.P x) (M.P y) = N.P (d x y))
    (hs : ∀ x y, h (L.s x) (M.s y) = N.s (u x y))
    (hd : ∀ i j, ∀ x ∈ L.F i, ∀ y ∈ M.F j, d x y ∈ N.F (i+j))
    (hh : ∀ i j, ∀ x ∈ L.S i, ∀ y ∈ M.S j, h x y ∈ N.S (i+j))
    (x : H) (y : H') : N.lead (h x y) = h (L.lead x) (M.lead y) := by
  induction x using L.split_induction with
  | zero => simp
  | add x x' ix ix' => simp [ix, ix']
  | mem i x hx =>
    induction y using M.split_induction with
    | zero => simp
    | add y y' iy iy' => simp [iy, iy']
    | mem j y hy =>
      rw [N.lead_of_mem (hh i j x hx y hy), L.lead_of_mem hx, M.lead_of_mem hy]
      replace hx := L.sub_span i hx
      replace hy := M.sub_span j hy
      induction hx using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ix ix' => simp [ix, ix']
      | smul _ _ _ ix => simp [ix]
      | mem x hx =>
        induction hy using Submodule.span_induction with
        | zero => simp
        | add _ _ _ _ iy iy' => simp [iy, iy']
        | smul _ _ _ iy => simp [iy]
        | mem y hy =>
          obtain ⟨x,hx,rfl⟩ := hx
          obtain ⟨y,hy,rfl⟩ := hy
          obtain ⟨x',hx'⟩ := L.filtered i x hx
          obtain ⟨y',hy'⟩ := M.filtered j y hy
          rw [ha, L.step_eq hx hx', M.step_eq hy hy', hs]
          refine N.step_eq (hd i j x hx y hy) ?_
          rw [← hp, hx', hy', pow_add, map_smul u, LinearMap.smul_apply, map_smul, smul_smul]

private theorem span_spec_top
    (lead_surj : Function.Surjective L.lead) :
    Submodule.span k (L.s '' {y | ∃ i, ∃ x ∈ L.F i, L.P x = t ^ i • y}) = ⊤ := by
  refine top_unique fun z hz => ?_
  clear hz
  obtain ⟨z,rfl⟩ := lead_surj z
  induction z using L.split_induction with
  | zero => simp
  | add _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | mem i z hz =>
    rw [L.lead_of_mem hz]
    replace hz := L.sub_span i hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
    | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    | mem z hz =>
      obtain ⟨x,hx,rfl⟩ := hz
      obtain ⟨y,hy⟩ := L.filtered i x hx
      rw [L.step_eq hx hy]
      exact Submodule.subset_span ⟨y, ⟨i,x,hx,hy⟩, rfl⟩

private lemma mem_ker [Module.Finite R U] [Module.Free R U]
    (s : U → H) (hs : IsBC π s) (y : U) (hy : s y = 0) :
    y ∈ RingHom.ker π • (⊤ : Submodule R U) := by
  let b := Module.Free.chooseBasis R U
  rw [← b.sum_repr y]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
  obtain ⟨f,hf⟩ := hs.exists_lift (π.toSemilinearMap.comp (b.coord i))
  change π ((b.coord i) y) = 0
  exact (hf y).symm.trans (by rw [hy, map_zero])

/-- Filtered generation from surjectivity on leading terms. -/
public lemma gen_of_lead [Module.Finite R U] [Module.Free R U]
    (surj : Function.Surjective π)
    (ker : RingHom.ker π ≤ Ideal.jacobson ⊥)
    (lead_surj : Function.Surjective L.lead) :
    Submodule.span R {y | ∃ i, ∃ x ∈ L.F i, L.P x = t ^ i • y} = ⊤ := by
  let : RingHomSurjective π := ⟨surj⟩
  have hs := L.span_spec_top lead_surj
  rw [show L.s = L.s_bc.linearMap from rfl, ← Submodule.map_span] at hs
  apply top_unique
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top ker ?_
  intro x _
  obtain ⟨y,hy,h⟩ := hs.ge (Submodule.mem_top : L.s x ∈ (⊤ : Submodule k H))
  refine Submodule.mem_sup.mpr ⟨y, hy, x-y, mem_ker _ L.s_bc _ ?_, add_sub_cancel ..⟩
  change L.s_bc.linearMap _ = _
  rw [map_sub, h]
  exact sub_self _

/-- Base change to a field in which `t` is invertible. -/
public lemma iso_of_gen [Nontrivial R] [Module.Finite K D] [Module.Free R U]
    {B : Type*} [Field B] (σ : R →+* B)
    (ht : σ t ≠ 0)
    {V : Type*} [AddCommGroup V] [Module B V] {v : U → V} (bv : IsBC σ v)
    (gen : Submodule.span R {y | ∃ i, ∃ x ∈ L.F i, L.P x = t ^ i • y} = ⊤) :
    IsBC (σ.comp ι) (fun x => v (L.P x)) := by
  have : RingHomCompTriple ι σ (σ.comp ι) := ⟨rfl⟩
  let f : D →ₛₗ[σ.comp ι] V := bv.linearMap.comp L.P
  refine IsBC.of_span_of_finrank_le f ?_ ?_
  · let Z := Submodule.span B (Set.range f)
    apply top_unique
    rw [← bv.span_range]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,rfl⟩
    change v y ∈ Z
    induction gen.ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
    | zero => rw [bv.map_zero]; exact Z.zero_mem
    | add _ _ _ _ ih jh => rw [bv.map_add]; exact Z.add_mem ih jh
    | smul _ _ _ ih => rw [bv.map_smul]; exact Z.smul_mem _ ih
    | mem y hy =>
      obtain ⟨i,x,_,e⟩ := hy
      apply (Z.smul_mem_iff (pow_ne_zero i ht)).mp
      rw [← map_pow, ← bv.map_smul, ← e]
      exact Submodule.subset_span ⟨x,rfl⟩
  · rw [bv.finrank_eq, ← L.s_bc.finrank_eq, L.a_bc.finrank_eq]

end LeadingData
end OAI.NumberTheory.Transcendence.Deep
