module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Reward
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Vessel
public import OAI.NumberTheory.Langlands.AG.AffineEtale
import OAI.NumberTheory.Langlands.AG.LocalPush
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Meadow accounting on the ordinary model

Measure the push from meadow when using q-rooted coordinates, and
pull back along the étale chart in the raw root model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall

section
variable {k : Type} [Field k] {ι : Type} [Finite ι]
variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k]

lemma plane_top (x : (Plane k ι).Pt) (hx : iDim x = Nat.card ι) :
    ptSpec _ x = ⊥ := by
  have h := (plane_smooth k ι).flat
  have := h.rep.source
  let η : (Plane k ι).Pt := (ptSpec _).symm ⊥
  have e : ptSpec _ η = ⊥ := (ptSpec _).apply_symm_apply _
  have le : η ≤ x := by
    change η ⤳ x
    rw [← (ptSpec _).isInducing.specializes_iff, e, ← PrimeSpectrum.le_iff_specializes]
    exact bot_le
  have d : iDim η ≤ Nat.card ι := bound h (Set.mem_univ η)
  have := CycleAPI.t0 (Plane k ι)
  have eq : η = x := by
    by_contra ne
    exact (iDim_lt (CycleAPI.dim_finite _) (le.lt_of_ne ne)).not_ge (d.trans hx.ge)
  rwa [← eq]

private lemma rescale [AmpleAPI] {n : ℕ} (hn : 0 < n)
    (a : CH (Plane k ι)) (da : a ∈ grade _ (Nat.card ι))
    (eq : push (Spec.map (tune k fun _ => n)) a = fundamental _) :
    (n : ℚ) ^ Nat.card ι • a = fundamental _ := by
  let o := center k ι
  have h := plane_smooth k ι
  have := h.rep.source
  have hd := h.duality
  have ha := single_top o ((ptSpec _).symm ⊥) (fun x dx => (ptSpec _).injective (by
    rw [(ptSpec _).apply_symm_apply]; exact plane_top x dx))
    da (fundamental_grade h.flat) hd
  let := Fintype.ofFinite ι
  have pos : ∀ _ : ι, 0 < n := fun _ => hn
  obtain ⟨prop, cost⟩ := tune_cost (k := k) (e := fun _ => n) pos
  have h1 := localDegree_push_one prop (isolated_open (.of_isIso (𝟙 _)) o)
    o (center_tune pos) tune_unique a hd
  rw [eq, localDegree_id o hd, Category.comp_id, ha, cost_smul _ hd, cost,
    Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  rw [ha, smul_smul, mul_comm, ← h1, one_smul]

end

section
variable (G : Ground) (ι : Type) [Finite ι]
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)] [Kit G.k]

lemma meadow_equiv : BEquiv (G.meadowFlat ι) := by
  have : Good (G.unitFlat ι) := (space_smooth G.k ι).rep.source
  have := ChowModelAPI.zariski (G.unitFlat ι)
  exact (BEquiv.iso _).comp (ChowModelAPI.proj_equiv G.p (G.unitFlat ι))

private lemma meadow_scale [AmpleAPI] (p : G.meadow ι ⟶ Plane G.k ι)
    {n : ℕ} (hn : 0 < n)
    (e : p ≫ Spec.map (tune G.k fun _ => n) ≫ plane G.k _ = G.meadowFlat _) :
    BProper p ∧
    push p ((n : ℚ) ^ Nat.card ι • (G.meadowOp _).eval (ptClass _)) = fundamental _ := by
  have hu := (space_smooth G.k ι).flat
  have hu' : Good (G.unitFlat ι) := hu.rep.source
  have he := meadow_equiv G ι
  have := he.proper.rep.source
  have := (plane_smooth G.k ι).rep.source
  have h : push (G.meadowFlat ι) ((G.meadowOp ι).eval (ptClass _)) = fundamental _ := by
    rw [Ground.meadowOp, dite_eq_left he, Op.thenAs_eval _ _ _ he.proper.rep]
    exact he.push_op (.id_horiz _) _
  let := Fintype.ofFinite ι
  have pt := (tune_cost (k := G.k) (e := fun _ : ι => n) (fun _ => hn)).1
  have pi := (BEquiv.iso (plane G.k ι)).proper
  have pp := BProper.of_comp (e ▸ he.proper) (pt.comp pi).rep (f := p)
  refine ⟨pp, ?_⟩
  rw [map_smul]
  refine rescale hn _ (push_grade pp (he.reflect (.id_horiz _) (by
    rw [h]; exact fundamental_grade hu))) ?_
  apply (push_bijective (plane G.k ι)).1
  rw [iso_fund _ hu, ← push_comp pt pi, ← push_comp pp (pt.comp pi), e, h]

end

variable {G : Ground} {σ ρ : Type} [Finite σ] [Finite ρ] {D : Raw G σ ρ}

def Root.scale (M : Root D) : ℚ := (M.q : ℚ) ^ Nat.card (I σ ρ)

namespace Root.FieldView

variable {M : Root D} {H : Geometry D} (W : M.FieldView H)
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)] [Kit G.k] [AffineEtaleAPI G.k]

include W

omit [Finite σ] [Finite ρ] in
lemma raw_flat : BFlat (Spec.map (M.raw ≫ toAway M.s)) 0 :=
  ((affine_spec _).bsmooth_etale W.etale).flat

omit [Finite σ] [Finite ρ] in
lemma chart_flat : BFlat H.chart 0 := W.raw_flat.base W.square.flip

lemma foot_flat : BFlat (toPt (Spec (AwayAlg M.s))) (Nat.card (I σ ρ)) :=
  abs_flat W.raw_flat (plane_smooth _ _).flat

variable [AmpleAPI] [ChartChow G.k]

lemma footprint [Good (Spec D.R)] {a b} (ab : H.Lands a b) :
    BProper W.foot ∧ push W.foot (pull H.j (M.scale • a)) = fundamental _ := by
  obtain ⟨p, e⟩ := meadow_scale G _ W.proj M.pos W.power
  have f := (plane_smooth G.k (I σ ρ)).flat
  have := f.rep.source
  have := p.rep.source
  refine ⟨p.base W.square, ?_⟩
  rw [← pull_fund W.raw_flat f, ← e, pull_push W.square.flip p W.raw_flat,
    map_smul, pull, ab.a_oriented, Ground.chartOp, Op.thenAs_eval _ _ _ W.chart_flat.rep,
    map_smul (pull H.chart)]
  rfl

end Root.FieldView
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
