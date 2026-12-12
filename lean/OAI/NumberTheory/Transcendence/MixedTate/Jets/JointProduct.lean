module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointProductDatum
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointWide

/-!
# Existence of the product setup

* Products of adapters using a common similitude.
* Products of levels and canonical models.
* Products of local coordinates and branches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

open Exponential.Siegel Matrix Groups
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I] [DecidableEq I]


/-- Interface for restricting the match on the right to a subgroup
of similitudes containing the derived group. -/
def CanRestrict : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} (M : Match G H),
    QRed G → QRed H → (∀ a ∈ ⁅H, H⁆, IsGSp a) →
    ∀ (τ : Mat g), IsSiegel τ → (∀ s, symH τ s ∈ H) →
    ∃ K ≤ H, ⁅H, H⁆ ≤ K ∧ SymGroup K τ ∧ ∃ M' : Match G K,
      ∀ a ∈ G, ∀ b ∈ K, M.left.proj a = M.right.proj b →
        M'.left.proj a = M'.right.proj b

variable (F : I → Setup)

abbrev bases : ∀ i, Mat (genera F i) := fun i => (F i).A.base
abbrev factors : ∀ i, Subgroup (GL (Idx (genera F i)) ℂ) := fun i => (F i).A.H

structure Core where
  A : ProdAdapter F
  sandwich : Sandwiched (factors F) A.H
  sum : (∀ i, Dom (F i).A.D) ≃ₜ Dom A.D
  sum_val (t) : (sum t).val = tauSum (g := genera F) (fun i => (t i).val)
  ident_sum (t) : (A.ident (sum t)).val =
    blockH (.refl _) (fun i => ((F i).A.ident (t i)).val)

/-- The adapter for the product can be taken with the evident identification. -/
lemma exists_core [Domains] [LieTheory] (r : CanRestrict) : Nonempty (Core F) := by
  have h : ∀ i, SymGroup (factors F i) (bases F i) := fun i => (F i).A.sym
  have d : Datum (prodGroup F) (prodMap F) := datum_block _ fun i => (F i).A.datum
  let M := matchBlock (.refl _) (stdSym (genera F)) (fun i => (F i).A.M)
  obtain ⟨K, hi, lo, sym, M', fits⟩ :=
    r M d.qred (qRed_block _ fun i => (h i).qred)
      (isGSp_commutator_block _ h)
      _ (isSiegel_tauSum _ _ fun i => (h i).siegel)
      (symH_tauSum_mem _ h)
  have hk : Sandwiched (factors F) K := ⟨lo, hi⟩
  obtain ⟨sum, hs⟩ := sandwich_sum _ hk h sym
  let ident : Dom (lieLoc K) ≃ₜ domain (prodGroup F) (prodMap F) :=
    sum.symm.trans ((Homeomorph.piCongrRight fun i => (F i).A.ident).trans
      (blockDomain _ _ _))
  have hid (t) : (ident (sum t)).val =
      blockH (.refl _) (fun i => ((F i).A.ident (t i)).val) := by
    simp only [ident, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  have he (z) : M'.left.push (ident z).val = M'.right.push (symH z.val) := by
    funext s
    apply fits _ ((Domains.datum_of d (domain_subset (ident z).property)).hodge.mem s)
      _ ((Domains.sym_of_loc sym z.property).mem s)
    obtain ⟨t, rfl⟩ := sum.surjective z
    rw [hid, hs, symH_tauSum _ _ fun i => (t i).property.1]
    exact matchBlock_proj _ _ _ _ _
      (fun i => ((F i).A.datum_at (t i)).hodge.mem s)
      (fun i => ((F i).A.sym_at (t i)).mem s)
      (fun i => congrFun ((F i).A.ident_fits (t i)) s)
  have he0 : M'.left.push (prodMap F) = M'.right.push (symH (tauSum (bases F))) := by
    let t (i) : Dom (F i).A.D := ⟨_, Domains.sym_loc (h i)⟩
    have h0 : (fun i => ((F i).A.ident (t i)).val) = fun i => (F i).x :=
      funext fun i => Domains.ident_base _ _ rfl
    specialize he (sum t)
    rw [hid, h0, hs] at he
    exact he
  exact ⟨⟨⟨⟨d, K, _, sym, M', he0⟩, ident, he⟩, hk, sum, hs, hid⟩⟩


lemma arithmetic_prod : Arithmetic (prodLevel F) :=
  arithmetic_block _ fun i => (F i).arithmetic

lemma free_prod : ActionFree (prodGroup F) (prodMap F) (prodLevel F) :=
  actionFree_block _ fun i => (F i).free

variable {F}

open CategoryTheory Analytic Filter Topology

namespace Core

variable (c : Core F)

lemma orbit (t u) :
    (∃ γ ∈ c.A.level (prodLevel F), γ (c.sum t) = c.sum u) ↔
      ∀ i, (F i).u (t i) = (F i).u (u i) := by
  rw [Adapter.level_orbit _ (arithmetic_prod F).rational,
    (blockEquiv (.refl _) (fun i => (F i).G)).surjective.exists]
  simp only [prodLevel, mem_blockLevel_equiv, c.ident_sum, conjH_blockEquiv,
    (blockH_injective _).eq_iff, funext_iff,
    (F _).model.orbit, Adapter.level_orbit _ (F _).arithmetic.rational]
  constructor
  · rintro ⟨a, ha, h⟩ i
    exact ⟨a i, ha i, h i⟩
  · intro h
    choose a ha ha' using h
    exact ⟨a, ha, ha'⟩

variable {X : Var} {p : ∀ i, X ⟶ (F i).S} (w : Wide X p)

def u : Dom c.A.D → pts X :=
  w.pt.symm ∘ (fun t i => (F i).u (t i)) ∘ c.sum.symm

lemma proj_sum (t) (i) : (p i).pt (c.u w (c.sum t)) = (F i).u (t i) := by
  simp [u, Wide.proj_symm]


lemma model [Models] [Domains] [LieTheory] :
    Model c.A.D (c.A.level (prodLevel F)) X (c.u w) where
  qp := w.qp
  smooth := w.smooth
  surj := by
    apply w.pt.symm.surjective.comp
    apply Function.Surjective.comp _ c.sum.symm.surjective
    intro x
    choose t ht using fun i => (F i).model.surj (x i)
    exact ⟨t, funext ht⟩
  iso z := (w.iso_symm _).comp
    ((iso_pi (fun i => (F i).u) _ (fun i => (F i).model.iso _)).comp
      (sum_symm_holIsoAt c.sum.toEquiv c.sum_val z))
  orbit y z := by
    obtain ⟨y, rfl⟩ := c.sum.surjective y
    obtain ⟨z, rfl⟩ := c.sum.surjective z
    rw [c.orbit, ← w.pt.injective.eq_iff]
    simp only [funext_iff, Wide.pt_apply, proj_sum]
  special y hy := by
    obtain ⟨t, rfl⟩ := c.sum.surjective y
    rw [c.sum_val, cm_tauSum _ fun i => (t i).property.1] at hy
    exact w.arith _ fun i => by rw [proj_sum]; exact (F i).model.special _ (hy i)

abbrev splitVars (F : I → Setup) (z : (Σ i, (F i).ι) → ℂ) (i : I) (j : (F i).ι) : ℂ :=
  z ⟨i, j⟩

omit [DecidableEq I] in
lemma splitVars_iso (F : I → Setup) : HolIsoAt (splitVars F) 0 :=
  ⟨regAt_pi.mpr (fun i => regAt_pi.mpr (fun j =>
    regAt_apply (T := fun _ : Σ i, (F i).ι => ℂ) ⟨i, j⟩)),
    (fun z j => z j.1 j.2),
    regAt_pi.mpr (fun j => (regAt_apply j.2).comp (regAt_apply j.1)),
    .rfl, .rfl⟩

lemma branch :
    Branch (c.sum fun i => (F i).τ) (prodCoords F p ∘ c.u w)
      (prodBranch F (A := c.A) c.sum) where
  value := congrArg _ (funext fun i => (F i).branch.value)
  iso := (sum_holIsoAt c.sum.toEquiv c.sum_val _).comp
    ((iso_pi (fun i => (F i).f) (splitVars F 0) (fun i => (F i).branch.iso)).comp (splitVars_iso F))
  germ := by
    have hi (i) : ∀ᶠ z in 𝓝 0,
        (F i).y ((F i).u ((F i).f (splitVars F z i))) = splitVars F z i :=
      ((continuous_apply i).continuousAt.comp
        (splitVars_iso F).holAt.continuousAt).eventually (F i).branch.germ
    filter_upwards [eventually_all.mpr hi] with z hz
    funext j
    simp only [Function.comp_apply, prodCoords, prodBranch, proj_sum]
    exact congrFun (hz j.1) j.2


def product [Models] [Domains] [LieTheory] : Product F where
  A := c.A
  sum := c.sum
  sum_val := c.sum_val
  ident_sum := c.ident_sum
  arithmetic := arithmetic_prod _
  free := free_prod _
  S := X
  p := p
  isLimit := w.isLimit
  u := c.u w
  proj_sum := c.proj_sum w
  model := c.model w
  arith := w.arith _ fun i => by rw [proj_sum]; exact (F i).arith
  localCoord := w.coord _ (fun i => (F i).y) fun i => by rw [proj_sum]; exact (F i).localCoord
  branch := c.branch w

end Core

lemma exists_product [Models] [Domains] [LieTheory] (r : CanRestrict) (F : I → Setup) :
    ∃ P : Product F, Sandwiched (factors F) P.A.H := by
  obtain ⟨c⟩ := exists_core F r
  obtain ⟨X, p, w⟩ := Wide.exists_wide (fun i => (F i).S)
    (fun i => (F i).model.smooth) (fun i => (F i).model.qp)
  exact ⟨c.product w, c.sandwich⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint
