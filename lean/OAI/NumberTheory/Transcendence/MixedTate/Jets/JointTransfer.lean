module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointProduct
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.ResultBasic
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import OAI.NumberTheory.Transcendence.MixedTate.Jets.JetMap

/-!
# Transfer of orbits and towers to tuples

Use the rational linear embedding into jets on the product, in
charts. This identifies the tuple orbit for tuple MT in the standard
chart (or transport by a GL-tuple) with the orbit for MT on the
product in the corresponding block chart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

open Exponential.Siegel Matrix Groups
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I] [DecidableEq I]


variable {g : I → ℕ}

abbrev symBlock : (∀ i, GL (Idx (g i)) ℂ) →* GL (Idx (genus g)) ℂ :=
  blockGL (stdSym g)

/-! ### Action formulas -/

section Flags

variable {R : Type} [CommRing R] [Algebra ℂ R]
  (a : ∀ i, GL (Idx (g i)) ℂ) (z : ∀ i, Flag (g i) R)

omit [Algebra ℂ R] in
lemma fromRows_block (w : ∀ i, Flag (g i) R) :
    fromRows (block (std g) z) (block (std g) w) =
      blocks (stdSym g) (std g) (fun i => fromRows (z i) (w i)) := by
  apply blocks_ext (stdSym g) (std g)
  · intro i x y
    rw [blocks_apply_eq]
    cases x <;> exact blocks_apply_eq ..
  · intro i j x y h
    rw [blocks_apply_ne _ _ _ _ _ h]
    cases x <;> exact blocks_apply_ne _ _ _ _ _ h

omit [Algebra ℂ R] in
lemma graph_block :
    Flags.graph (block (std g) z) =
      blocks (stdSym g) (std g) (fun i => Flags.graph (z i)) := by
  rw [Flags.graph, ← block_one (std g), neg_blocks, fromRows_block]
  rfl

lemma image_block :
    Flags.image (symBlock a) (block (std g) z) =
      fromRows (block (std g) (fun i => Flags.top (a i) (z i)))
        (block (std g) (fun i => Flags.bottom (a i) (z i))) := by
  rw [Flags.image, symBlock, val_blockGL, map_blocks _ _ _ _ (map_zero _),
    graph_block, mul_blocks, fromRows_block]
  simp only [Flags.panes, Flags.image]

lemma top_block : Flags.top (symBlock a) (block (std g) z) =
    block (std g) (fun i => Flags.top (a i) (z i)) := by
  rw [Flags.top, image_block]; rfl

lemma bottom_block : Flags.bottom (symBlock a) (block (std g) z) =
    block (std g) (fun i => Flags.bottom (a i) (z i)) := by
  rw [Flags.bottom, image_block]; rfl

lemma admissible_block : Flags.Admissible (symBlock a) (block (std g) z) ↔
    ∀ i, Flags.Admissible (a i) (z i) := by
  rw [Flags.Admissible, top_block, isUnit_block]; rfl

lemma act_block (h : ∀ i, Flags.Admissible (a i) (z i)) :
    Flags.act (symBlock a) (block (std g) z) =
      block (std g) (fun i => Flags.act (a i) (z i)) := by
  rw [Flags.act, bottom_block, top_block, inv_block _ _ h, mul_blocks, neg_blocks]; rfl

lemma fixes_block : Flags.Fixes (symBlock a) (block (std g) z) ↔
    ∀ i, Flags.Fixes (a i) (z i) := by
  unfold Flags.Fixes
  rw [admissible_block, forall_and]
  apply and_congr_right
  intro h
  rw [act_block _ _ h, (blocks_injective ..).eq_iff, funext_iff]

end Flags


/-! ### Effective dimension -/

lemma kernel_mono_eq [LieTheory] {n : ℕ} {H K M : Subgroup (GL (Idx n) ℂ)}
    (lo : ⁅H, H⁆ ≤ K) (up : K ≤ H) (q : QRed H) (h : M ≤ H) (τ : Mat n) :
    Flags.kernel M K τ = Flags.kernel M H τ := by
  ext m
  refine ⟨?_, fun ⟨hm, hf⟩ => ⟨hm, fun _ ha => hf _ (up ha)⟩⟩
  rintro ⟨hm, hf⟩
  refine ⟨hm, ?_⟩
  intro a ha
  obtain ⟨d, hd, z, hz, rfl⟩ := derived_center q ha
  have he : (d * z)⁻¹ * m * (d * z) = d⁻¹ * m * d := by
    rw [hz.2 d (up (lo hd)), _root_.mul_inv_rev, ← mul_assoc, mul_assoc _ m z,
      hz.2 m (h hm)]
    group
  rw [he]
  exact hf d (lo hd)

lemma kernel_block
    (M : Subgroup (∀ i, GL (Idx (g i)) ℂ))
    (H : ∀ i, Subgroup (GL (Idx (g i)) ℂ))
    (τ : ∀ i, Mat (g i)) :
    Flags.kernel (M.map symBlock) (blockGroup (stdSym g) H) (tauSum τ) =
      symBlock '' tupleKernel M H τ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨m, hm, rfl⟩, hf⟩
    refine ⟨m, ⟨hm, ?_⟩, rfl⟩
    intro i a ha
    let b : ∀ i, GL (Idx (g i)) ℂ := Pi.mulSingle i a
    have hb (k) : b k ∈ H k := by
      by_cases h : k = i
      · subst k; simpa [b]
      · simp [b, h]
    specialize hf (symBlock b) ((blockGL_mem ..).mpr hb)
    rw [← map_inv, ← map_mul, ← map_mul, fixes_block] at hf
    simpa [b] using hf i
  · rintro _ ⟨m, ⟨hm, hf⟩, rfl⟩
    refine ⟨⟨m, hm, rfl⟩, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := (mem_blockGroup ..).mp ha
    change Flags.Fixes ((symBlock b)⁻¹ * _ * symBlock b) _
    rw [← map_inv, ← map_mul, ← map_mul, fixes_block]
    exact fun i => hf i _ (hb i)

variable {F : I → Setup}

lemma Product.point_val (P : Product F) : P.point.val = tauSum (taus F) :=
  P.sum_val _

lemma Product.symMT_eq [Domains] (P : Product F) :
    symMT P.point.val = (jointMT F).map symBlock := by
  rw [P.point_val]
  exact symMT_tauSum _ fun i => (F i).τ.property.1

lemma Product.e_eq [LieTheory] [Domains] (P : Product F) (h : Sandwiched (factors F) P.A.H) :
    jointE F = effective P.A.H P.point.val := by
  rw [effective, kernel_mono_eq h.lower h.upper
    (qRed_block _ fun i => (F i).A.sym.qred) ((P.A.sym_at P.point).mt_le.trans h.upper),
    P.symMT_eq, P.point_val, kernel_block, Subgroup.coe_map]
  have dim (s : Set (∀ i, GL (Idx (genera F i)) ℂ)) : zdim (symBlock '' s) = zdim s :=
    (regular_blockGL _).zdim_image_of_injective (blockGL_injective _)
  rw [dim, dim]
  rfl

lemma Product.d_eq [LevelDatumTheory] (P : Product F) :
    jointD F = P.A.minDim P.u (P.u P.point) := by
  rw [(LevelDatumTheory.special P.A P.arithmetic P.free P.model).eq_mt, P.point_val]
  rfl

/-! ### Jet tuples -/

variable {r : ℕ}

lemma rename_split {ι κ : Type} (r : ℕ) {f : ι → κ} (h : Function.Injective f) :
    ∃ p : Jet κ r →ₐ[ℂ] Jet ι r, Function.LeftInverse p (Jet.rename f) := by
  suffices ∃ p : Jet κ r →ₐ[ℂ] Jet ι r, ∀ i, p (Jet.X r (f i)) = Jet.X r i by
    obtain ⟨p, hp⟩ := this
    have e : p.comp (Jet.rename f) = .id _ _ := Jet.hom_ext fun i => by simp [hp]
    exact ⟨p, fun z => DFunLike.congr_fun e z⟩
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨Jet.subst 0 (by simp), fun i => isEmptyElim i⟩
  | inr _ => exact ⟨Jet.rename (Function.invFun f), fun i => by
      rw [Jet.rename_X, Function.leftInverse_invFun h i]⟩

lemma zInducing_rename {ι κ : Type} [Finite ι] [Finite κ] {f : ι → κ}
    (h : Function.Injective f) : ZInducing (Jet.rename (r := r) f) := by
  obtain ⟨p, hp⟩ := rename_split r h
  exact zInducing_id.of_factors (Jet.regular_linear (Jet.rename f).toLinearMap)
    (Jet.regular_linear p.toLinearMap) hp

variable {ι : I → Type}

/-- Pull each jet along its projection, then take the diagonal blocks. -/
def blockJet (j : ∀ i, FlagJet (g i) (ι i) r) : FlagJet (genus g) (Σ i, ι i) r :=
  block (std g) (fun i => (j i).map (Jet.rename (Sigma.mk i)))

lemma blockJet_injective : Function.Injective (blockJet (g := g) (ι := ι) (r := r)) := by
  intro j k e
  funext i
  obtain ⟨_, h⟩ := rename_split r (f := Sigma.mk (β := ι) i) sigma_mk_injective
  exact Matrix.ext fun x y => h.injective
    (congrArg (· x y) (congrFun (blocks_injective _ _ e) i))

lemma zInducing_blockJet [∀ i, Finite (ι i)] :
    ZInducing (blockJet (g := g) (ι := ι) (r := r)) := by
  have h (i) : ZInducing (fun j : FlagJet (g i) (ι i) r =>
      j.map (Jet.rename (Sigma.mk (β := ι) i))) := by
    have h₀ : ZInducing (Jet.rename (r := r) (Sigma.mk (β := ι) i)) :=
      zInducing_rename sigma_mk_injective
    have h₁ := zInducing_piMap fun _ : Fin (g i) => h₀
    have h₂ := zInducing_piMap fun _ : Fin (g i) => h₁
    exact h₂
  have h₁ := zInducing_piMap h
  have h₂ := (zInducing_blocks (std g) (std g)).comp h₁
  exact h₂

variable (j : ∀ i, FlagJet (g i) (ι i) r)

lemma twist_blockJet (σ : GalC) :
    twist σ (blockJet j) = blockJet (twist σ j) := by
  rw [blockJet, blockJet, twist_blocks]
  exact congrArg _ (funext fun i => Matrix.ext fun x y => Jet.twist_rename ..)

omit [Fintype I] [DecidableEq I] in
lemma tupleField_le (E : IntermediateField qbar ℂ) :
    tupleField j ≤ E ↔ IsRationalPoint E j := by
  simp only [tupleField, iSup_le_iff, jetField_le_iff]
  exact isRationalPoint_pi_iff.symm

lemma jetField_blockJet : jetField (blockJet j) = tupleField j := by
  apply eq_of_forall_ge_iff
  intro E
  rw [jetField_le_iff, tupleField_le]
  simp only [IsRationalPoint, twist_blockJet, blockJet_injective.eq_iff]

variable (a : ∀ i, GL (Idx (g i)) ℂ)

lemma admissible_blockJet :
    Flags.Admissible (symBlock a) (blockJet j) ↔ TupleAdmissible a j := by
  rw [blockJet, admissible_block]
  refine forall_congr' fun i => ?_
  have : IsLocalHom (Jet.rename (r := r) (Sigma.mk (β := ι) i)) := by
    obtain ⟨p, hp⟩ := rename_split r (f := Sigma.mk (β := ι) i) sigma_mk_injective
    exact ⟨fun x h => hp x ▸ h.map p⟩
  exact Flags.admissible_map_iff _

lemma act_blockJet (h : TupleAdmissible a j) :
    Flags.act (symBlock a) (blockJet j) = blockJet (tupleAct a j) := by
  rw [blockJet, act_block _ _ (fun i => (h i).map _), blockJet]
  exact congrArg _ (funext fun i => Flags.act_map _ (h i))

variable (M : Subgroup (∀ i, GL (Idx (g i)) ℂ))

lemma orbit_blockJet :
    Flags.orbit (symBlock a) (M.map symBlock) (blockJet j) =
      blockJet '' tupleOrbit a M j := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨m, hm, rfl⟩, h, rfl⟩
    rw [← map_mul, admissible_blockJet] at h
    rw [← map_mul, act_blockJet _ _ h]
    exact ⟨_, ⟨_, hm, h, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨m, hm, h, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
    rw [← map_mul, admissible_blockJet, act_blockJet _ _ h]
    exact ⟨h, rfl⟩

lemma tupleOrbit_eq :
    tupleOrbit a M j = blockJet ⁻¹' Flags.orbit (symBlock a) (M.map symBlock) (blockJet j) := by
  rw [orbit_blockJet, Set.preimage_image_eq _ blockJet_injective]

lemma zClosureOver_blockJet [∀ i, Finite (ι i)] (E : IntermediateField qbar ℂ) :
    zClosureOver E {j} = blockJet ⁻¹' zClosureOver E {blockJet j} := by
  unfold zClosureOver
  rw [zInducing_blockJet.zClosure_eq]
  simp only [Set.image_iUnion, Set.image_singleton, twist_blockJet]

lemma rat_symBlock (h : IsRationalPoint qbar a) : IsRationalPoint qbar (symBlock a) :=
  (isRationalPoint_blockGL _).mpr (isRationalPoint_pi_iff.mp h)

/-- The orbit statement transports along the embedding. -/
lemma tupleOrbitResult [∀ i, Finite (ι i)] {E : IntermediateField qbar ℂ}
    (h : OrbitResult E (M.map symBlock) (blockJet j)) :
    TupleOrbitResult E M j where
  locallyClosed a := by
    rw [tupleOrbit_eq]
    let := zariski (∀ i, FlagJet (g i) (ι i) r)
    let := zariski (FlagJet (genus g) (Σ i, ι i) r)
    exact (h.locallyClosed _).preimage zInducing_blockJet.regular.continuous
  defined a ha := by
    rw [tupleOrbit_eq]
    intro σ hσ x hx
    rw [Set.mem_preimage, ← twist_blockJet]
    exact h.defined _ (rat_symBlock _ ha) _ hσ hx
  generic a ha := by
    rw [tupleOrbit_eq]
    rintro ⟨_, hne⟩
    obtain ⟨hd, hg⟩ := h.generic _ (rat_symBlock _ ha) ⟨_, hne⟩
    rw [admissible_blockJet] at hd
    rw [zClosureOver_blockJet, ← act_blockJet _ _ hd]
    exact ⟨hd, Set.preimage_mono hg⟩
  field_eq a ha hd := by
    rw [← jetField_blockJet, ← jetField_blockJet, ← act_blockJet _ _ hd]
    exact h.field_eq _ (rat_symBlock _ ha) ((admissible_blockJet ..).mpr hd)

/-! ### Result transfer -/

open Analytic

abbrev Product.branchFn (P : Product F) := prodBranch F (A := P.A) P.sum

/-- The block embedding carries the tuple of jets to the jet through r
for the product branch. -/
lemma Product.invJet_eq (P : Product F) (r : ℕ) :
    invJet P.branchFn r = blockJet (tupleJets F r) := by
  apply blocks_ext (std (genera F)) (std (genera F))
  · intro i x y
    simp only [invJet, of_apply, Product.branchFn, prodBranch, P.sum_val, tauSum,
      blockJet, block, blocks_apply_eq]
    have hol := holAt_mat_iff.mp (regAt_subtype.mp (F i).branch.iso.holAt) x y
    exact jet_rename _ _ hol.analyticAt
  · intro i k x y h
    simp only [invJet, of_apply, Product.branchFn, prodBranch, P.sum_val, tauSum,
      blockJet, block, blocks_apply_ne _ _ _ _ _ h, jet_const, map_zero]


/-- Transfer the single result on this product to the tuple result. -/
lemma Product.transfer [LieTheory] [Domains] [LevelDatumTheory] (P : Product F)
    (hs : Sandwiched (factors F) P.A.H)
    {E : IntermediateField qbar ℂ}
    (h : Result E P.point.val (P.A.minDim P.u (P.u P.point))
      (effective P.A.H P.point.val) (invJet P.branchFn)) :
    FamilyResult F E where
  orbit r := by
    have hr := h.orbit r
    rw [P.symMT_eq, P.invJet_eq] at hr
    exact tupleOrbitResult _ _ hr
  tower := by
    rw [P.d_eq, P.e_eq hs]
    simpa only [P.invJet_eq, jetField_blockJet] using h.tower

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint
