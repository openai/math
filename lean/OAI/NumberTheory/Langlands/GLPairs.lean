module

public import OAI.NumberTheory.Langlands.BZ.HopfTheory
public import OAI.NumberTheory.Langlands.SmRep.ExactOp
import OAI.NumberTheory.Langlands.SmRep.ExactOp.ExactOpLength
import OAI.NumberTheory.Langlands.SmRep.Factor
import OAI.NumberTheory.Langlands.SmRep.OuterIrred
import OAI.Topology.Langlands.TotallyDisconnected

/-!
# Pairs of GL groups

Recording constituents as pairs of classes. External tensor product.
Also a helper computing constituents of binary exact operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep.ExactOp

variable {G H L : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group L] [TopologicalSpace L] {π : SmRep G} {τ : SmRep H}
variable {F : SmRep G → SmRep H → SmRep L}
  (hr : ∀ b, ExactOp (fun a => F a b)) (hl : ∀ a, ExactOp (F a))

include hr hl

lemma finiteLength₂_iff (hπ : π.FiniteLength) (hτ : τ.FiniteLength) :
    (F π τ).FiniteLength ↔
      ∀ x ∈ π.factors, ∀ y ∈ τ.factors, (F x.out y.out).FiniteLength := by
  rw [(hr τ).finiteLength_iff hπ]
  simp only [(hl _).finiteLength_iff hτ]

lemma finiteLength₂ (hir : ∀ a b, a.Irred → b.Irred → (F a b).FiniteLength)
    (hπ : π.FiniteLength) (hτ : τ.FiniteLength) :
    (F π τ).FiniteLength :=
  (finiteLength₂_iff hr hl hπ hτ).mpr fun x _ y _ => hir _ _ x.irred y.irred

lemma factors₂ (hπ : π.FiniteLength) (hτ : τ.FiniteLength) (hf : (F π τ).FiniteLength) :
    (F π τ).factors = π.factors.bind fun x => τ.factors.bind fun y => (F x.out y.out).factors := by
  rw [(hr τ).factors hπ hf]
  exact Multiset.bind_congr fun x hx =>
    (hl x.out).factors hτ (((hr τ).finiteLength_iff hπ).mp hf x hx)

end OAI.NumberTheory.Langlands.SmRep.ExactOp

namespace OAI.NumberTheory.Langlands.SmRep

open scoped TensorProduct

/-- A nonzero external tensor map gives nonzero maps of both components.
See also `isIso_outer_iff`. -/
lemma Hom.of_outer {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {π π' : SmRep G} {τ τ' : SmRep H} {f : (π.outer τ).Hom (π'.outer τ')} (hf : f ≠ 0) :
    (∃ g : π.Hom π', g ≠ 0) ∧ (∃ g : τ.Hom τ', g ≠ 0) := by
  obtain ⟨x,y,h⟩ : ∃ x y, f (x ⊗ₜ[ℂ] y) ≠ 0 := by
    by_contra! he
    apply hf
    ext t
    change f t = 0
    induction t using TensorProduct.inductionOn with
    | tmul => exact he _ _
    | add _ _ ih ih' => rw [map_add, ih, ih', add_zero]
  constructor
  · by_contra! he
    apply h
    apply contractRight_ext (V := π') (W := τ')
    intro m
    rw [map_zero]
    exact DFunLike.congr_fun (he (((π'.outerContractRight τ' m).comp
      (f.pull (.inl G H))).comp (π.outerInl τ y))) x
  · by_contra! he
    apply h
    apply contractLeft_ext (V := π') (W := τ')
    intro m
    rw [map_zero]
    exact DFunLike.congr_fun (he (((π'.outerContractLeft τ' m).comp
      (f.pull (.inr G H))).comp (π.outerInr τ x))) y

end OAI.NumberTheory.Langlands.SmRep

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {a b : ℕ}
variable {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
  {σ ρ : SmRep (MGL a K × MGL b K)}

lemma pairs_congr (h : σ.IsIso ρ) : pairs σ = pairs ρ := by
  rw [pairs, pairs, h.factors_eq]

lemma pairs_le (h : σ.IsSubquotient ρ) (hf : ρ.FiniteLength) : pairs σ ≤ pairs ρ :=
  Multiset.map_le_map (h.factors_le hf)

@[simp] lemma card_pairs (σ : SmRep (MGL a K × MGL b K)) :
    (pairs σ).card = σ.factors.card := Multiset.card_map ..

lemma pairs_eq_zero (h : σ.FiniteLength) : pairs σ = 0 ↔ Subsingleton σ := by
  rw [← Multiset.card_eq_zero, card_pairs, Multiset.card_eq_zero, h.factors_eq_zero]

@[simp] lemma pairOf_rank_left (σ : SmRep (MGL a K × MGL b K)) :
    (pairOf σ).1.rank = a := rfl

@[simp] lemma pairOf_rank_right (σ : SmRep (MGL a K × MGL b K)) :
    (pairOf σ).2.rank = b := rfl

lemma rank_pairs {p : Irr K × Irr K} (hp : p ∈ pairs σ) : p.1.rank = a ∧ p.2.rank = b := by
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp
  exact ⟨rfl, rfl⟩

lemma outer_repAt_inj {x x' y y' : Irr K}
    (hx : x.rank = a) (hx' : x'.rank = a) (hy : y.rank = b) (hy' : y'.rank = b) :
    ((x.repAt hx).outer (y.repAt hy)).IsIso ((x'.repAt hx').outer (y'.repAt hy')) ↔
      x = x' ∧ y = y' := by
  rw [SmRep.isIso_outer_iff (x.irred_repAt _) (y.irred_repAt _) (x'.irred_repAt _)
    (y'.irred_repAt _), Irr.repAt_isIso_repAt_iff, Irr.repAt_isIso_repAt_iff]

variable [LocalFld K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
lemma finiteLength_outer (hπ : π.FiniteLength) (hτ : τ.FiniteLength) :
    (π.outer τ).FiniteLength :=
  SmRep.ExactOp.finiteLength₂ (SmRep.exactOp_outer_right _) (SmRep.exactOp_outer_left _)
    (fun _ _ h h' => (h.outer h').finiteLength) hπ hτ

variable [PairTheory K]

lemma isIso_pairOf (h : σ.Irred) :
    σ.IsIso ((pairOf σ).1.rep.outer (pairOf σ).2.rep) := by
  change σ.IsIso ((splitPair σ).1.out.outer (splitPair σ).2.out)
  rw [splitPair]
  split
  next he => exact he.choose_spec
  next he =>
    obtain ⟨π, τ, hp, ht, i⟩ := h.factor (pair_admissible h)
    exact (he ⟨((Irr.ofRep π).val, (Irr.ofRep τ).val),
      i.trans ((Irr.isIso_ofRep hp).symm.outer (Irr.isIso_ofRep ht).symm)⟩).elim

lemma pairOf_eq_pair_iff (h : σ.Irred) {x y : Irr K} (hx : x.rank = a) (hy : y.rank = b) :
    pairOf σ = (x,y) ↔ σ.IsIso ((x.repAt hx).outer (y.repAt hy)) := by
  rw [Prod.ext_iff]
  simp only [← outer_repAt_inj (pairOf_rank_left σ) hx (pairOf_rank_right σ) hy]
  exact ⟨(isIso_pairOf h).trans, (isIso_pairOf h).symm.trans⟩

lemma pairOf_eq_iff (h : σ.Irred) (h' : ρ.Irred) :
    pairOf σ = pairOf ρ ↔ σ.IsIso ρ := by
  refine (pairOf_eq_pair_iff h (pairOf_rank_left ρ) (pairOf_rank_right ρ)).trans ?_
  exact ⟨fun e => e.trans (isIso_pairOf h').symm, fun e => e.trans (isIso_pairOf h')⟩

lemma pairOf_outer (hp : π.Irred) (ht : τ.Irred) :
    pairOf (π.outer τ) = (Irr.ofRep π, Irr.ofRep τ) :=
  (pairOf_eq_pair_iff (hp.outer ht) rfl rfl).mpr <|
    (Irr.isIso_ofRep hp).symm.outer (Irr.isIso_ofRep ht).symm

lemma pairs_irred (h : σ.Irred) : pairs σ = {pairOf σ} := by
  rw [pairs, h.factors, Multiset.map_singleton,
    (pairOf_eq_iff (σ.irr h).irred h).mpr ((SmRep.irr_eq_iff h _).mp rfl).symm]

lemma pairOf_mem_pairs (h : σ.Irred) (hf : ρ.FiniteLength) :
    pairOf σ ∈ pairs ρ ↔ σ.IsSubquotient ρ := by
  refine Iff.trans ?_ (hf.irr_mem_factors h)
  have (x : SmRep.Irr (MGL a K × MGL b K)) : pairOf x.out = pairOf σ ↔ σ.irr h = x := by
    rw [pairOf_eq_iff x.irred h, SmRep.irr_eq_iff]
    exact ⟨SmRep.IsIso.symm, SmRep.IsIso.symm⟩
  simp [pairs, this]

lemma mem_pairs (hf : σ.FiniteLength) {x y : Irr K} (hx : x.rank = a) (hy : y.rank = b) :
    (x,y) ∈ pairs σ ↔ ((x.repAt hx).outer (y.repAt hy)).IsSubquotient σ := by
  rw [← pairOf_mem_pairs ((x.irred_repAt _).outer (y.irred_repAt _)) hf,
    pairOf_outer (x.irred_repAt _) (y.irred_repAt _), x.ofRep_repAt, y.ofRep_repAt]

set_option backward.isDefEq.respectTransparency.types false in
lemma pairs_outer (hp : π.FiniteLength) (ht : τ.FiniteLength) :
    pairs (π.outer τ) = constituents π ×ˢ constituents τ := by
  rw [pairs, SmRep.ExactOp.factors₂ (SmRep.exactOp_outer_right _) (SmRep.exactOp_outer_left _)
    hp ht (finiteLength_outer hp ht)]
  simp only [Multiset.map_bind, constituents, SProd.sprod, Multiset.product, Multiset.bind_map,
    Multiset.map_map]
  congr 1
  funext x
  rw [← Multiset.bind_singleton]
  congr 1
  funext y
  change pairs _ = {(Irr.mk a x, Irr.mk b y)}
  rw [pairs_irred (x.irred.outer y.irred), pairOf_outer x.irred y.irred]
  simp only [← Irr.rep_mk, Irr.ofRep_rep]

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_pair_embeds (h : σ.FiniteLength) {f : σ.Hom (π.outer τ)} (hf : f ≠ 0) :
    ∃ p ∈ pairs σ, p.1.Embeds π ∧ p.2.Embeds τ := by
  have s : ((π.outer τ).sub f.range).IsSubquotient σ :=
    .of_surjective f.rangeRestrict_surjective
  obtain ⟨ρ, i, hr, hi⟩ := (s.finiteLength h).exists_irred_sub <|
    f.range.nontrivial_sub_iff.mpr (mt f.range_eq_bot.mp hf)
  refine ⟨pairOf ρ, (pairOf_mem_pairs hr h).mpr
    ((SmRep.IsSubquotient.of_injective hi).trans s), ?_⟩
  obtain ⟨e⟩ := (isIso_pairOf hr).symm
  have hne : f.range.incl.comp (i.comp e.toHom) ≠ 0 :=
    SmRep.Hom.ne_zero_of_injective (Subtype.val_injective.comp (hi.comp e.injective))
      ((isIso_pairOf hr).nontrivial_iff.mp hr.nontrivial)
  obtain ⟨⟨g,hg⟩,⟨k,hk⟩⟩ := SmRep.Hom.of_outer hne
  exact ⟨⟨rfl,g,(pairOf ρ).1.irred.injective hg⟩, ⟨rfl,k,(pairOf ρ).2.irred.injective hk⟩⟩

end OAI.NumberTheory.Langlands.BZ
