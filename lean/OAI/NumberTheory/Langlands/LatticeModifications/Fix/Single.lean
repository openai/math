module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelNormalization.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.SplitSlices
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
import OAI.NumberTheory.Langlands.LatticeModifications.PanelPoint
import OAI.NumberTheory.Langlands.AG.Op.Expansion.Haul
import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-!
# Single-step expansion

The input indices correspond to coordinate sections, by the
residue splitting and the panel test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory AG Space
namespace Fix

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]

private lemma panel_eq {R : CommAlgCat.{0} k} [PerfectRing R p]
    {s : Step n E} (c : chain p k [s] R)
    {x : latSpace p k n E R} (hx : c.src = x)
    {L M : Lats p n E R} (hl : L.pt = x) (hm : M.pt = c.tgt)
    (q : chain.PanelQ s x)
    (r : QuotientPoint R (L s.factor).Red s.grRank)
    (hr : M = L.modify s r)
    (h : ∀ v, v ∈ r.kernel ↔ lat.redEquiv (congrFun hl _) v ∈ q.kernel) :
    (chain.panel ..).app c = ⟨x,q⟩ := by
  subst x
  have : L = latSpace.lattices c.src := Lats.pt_bijective.injective
    (hl.trans (latSpace.pt_lattices _).symm)
  subst L
  have e : q.red = r := QuotientPoint.ext (Submodule.ext (fun v => (h v).symm))
  have hq : chain.sector c.edge_single = q := by
    rw [chain.sector_eq,e, ← hr, ←hm,latSpace.lattices_pt]
  nth_rewrite 1 [c.eq_single]
  exact congrArg (fun q => (⟨c.src,q⟩ : Grass _ _ R)) hq

variable {s : Step n E} (D : E → Fin n → ℤ)

private def piece (i : s.Idx) : Pieces (Fin n) s.grRank :=
  ⟨s.grSet i,s.grSet_card i⟩

omit [Finite E] in
private lemma piece_bijective : Function.Bijective (piece (s := s)) := by
  constructor
  · intro i j h
    have h : s.grSet i = s.grSet j := congrArg Subtype.val h
    apply Subtype.ext
    unfold Step.grSet at h
    split at h
    · exact h
    · simpa using congrArg (·ᶜ) h
  · rintro ⟨j,h⟩
    unfold Step.grRank at h
    split at h
    next hd => exact ⟨⟨j,h⟩,Subtype.ext (ite_eq_left hd)⟩
    next hd =>
      refine ⟨⟨jᶜ, ?_⟩,Subtype.ext ?_⟩
      · rw [Finset.card_compl,h,Fintype.card_fin,Nat.sub_sub_self s.rank_le]
      · simp [piece,Step.grSet,hd]

variable [Grass.API]

private lemma at_split (i : s.Idx) (c : torus p k n E ⟶ chain p k [s])
    (hx : c ≫ chain.src .. = splitMap p k D)
    (hy : c ≫ chain.tgt .. = splitMap p k (D + s.delta i.1)) :
    c ≫ chain.panel p k s =
      (splitSlices p k D s.factor).grass (piece i) ≫
      Grass.pullback (splitMap p k D) (latSpace.red p k n s.factor) _ := by
  let := chain.panel_zariski p k s
  apply PerfectLocal.hom_ext p
  intro R _ x
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.2 x
  refine panel_eq (c.app L.pt) (congrArg (fun f => f.app L.pt) hx)
    (splitMap_pt D L).symm ?_ _ _ (modify_split D L s i).symm ?_

  · rw [←splitMap_pt, ←hy]; rfl
  · intro v
    exact (weightProj_kernel D s.factor (L:=L) rfl _ _ v).trans
      ((splitSlices p k D s.factor).mem_pt (piece i) _ _).symm

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]
  [GrassChowAPI k] [FlatBasic k] [GrassExpansionAPI k] [ProperCancel (Space k)]
  [ChainOrientation p k n E] [PanelNormalization p k n E]
  {K : Type 1} [Field K] {φ : A (torus p k n E) →+* K}
  {z : E → Fin n → K}

theorem single {Y : Space k} {h : Y ⟶ chain p k [s]} {g : Y ⟶ torus p k n E}
    (Q : IsPullback h g (chain.src ..) (splitMap p k D))
    {t : s.Idx → (torus p k n E ⟶ Y)} (e : ∀ i, t i ≫ g = 𝟙 _)
    (hy : ∀ i, t i ≫ h ≫ chain.tgt .. = splitMap p k (D + s.delta i.1))
    (wt : (splitSlices p k D s.factor).Weight φ (z s.factor)) :
    Op.Expansion φ ((ChainOrientation.step s).base Q) t e (fun i => (factor z s i)⁻¹) := by
  let S := splitSlices p k D s.factor
  have hg := (grass_smooth (latSpace.hasRank_red p k n s.factor) s.grRank).flat
  refine Op.Expansion.haul_base (chain.panel_bequiv p k s) hg.rep (chain.panel_π ..) Q
    (Grass.isPullback ..) (t := fun i => S.grass (piece i)) (d := fun i => S.grass_π _) ?_ ?_
  · rw [PanelNormalization.panel,flatOp_base hg]
    let b : s.Idx ≃ _ := Equiv.ofBijective piece piece_bijective
    refine (wt.grass (by rw [Fintype.card_fin]; exact s.grRank_le)).reindex b.symm ?_ ?_
    · intro j; exact congrArg S.grass (b.apply_symm_apply j).symm
    · intro j
      obtain ⟨i,rfl⟩ := b.surjective j
      rw [b.symm_apply_apply]
      change (eg _ (s.grSet i))⁻¹ = _
      unfold Step.grSet
      split
      · rw [factor_down]; assumption
      · rw [factor_up_compl]; assumption
  · intro i
    rw [←Category.assoc]
    exact at_split D i _ (by rw [Category.assoc,Q.w, ←Category.assoc,e,Category.id_comp])
      (by rw [Category.assoc,hy])


end OAI.NumberTheory.Langlands.LatticeModifications.Fix
