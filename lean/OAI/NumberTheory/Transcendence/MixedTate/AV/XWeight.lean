module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XDeRham
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmHB

/-!
# Weights in lattice coordinates

We need only inclusion in certain annihilators.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Cell Geo AGp

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Deligne.extend Geo.dRforms SFT.extractD Cell.extractD


variable {k : Type} [Field k] (σ : k →+* ℂ) [Mixed] [Resolution]

local notation "s" => Sp.pt σ

namespace AGp

lemma gm_W_bot :
    (single (Gm k)).W σ ℂ 1 1 = ⊥ := by
  let X := single (Gm k)
  let e := Gm.hbEquiv s ℂ
  have h0 : X.W σ ℂ 1 0 = ⊥ := affine_W_bot σ ℂ _ (by decide)
  by_cases hf : X.F σ 1 1 = ⊥
  · have h : X.W σ ℂ 1 0 = ⊤ :=
      (X.isOpposed σ 1).W_top_of_FG_bot (q := 1) hf (by
        rw [barF, hf, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr
          (Function.LeftInverse.injective (X.barB_barB σ 1))]) (by decide)
    exact bot_unique ((le_top.trans_eq h.symm).trans_eq h0)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have h : X.F σ 1 1 = ⊤ := by
    refine top_unique fun y _ => ?_
    have hne' := (map_ne_zero_iff _ e.injective).mpr hne
    exact (show (e y / e x) • x = y from e.injective (by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne'])) ▸ Submodule.smul_mem _ _ hx
  exact (X.isOpposed σ 1).W_bot_of_FG_top (q := 1) h
    (by rw [barF, h, Submodule.comap_top]) (by decide)

lemma IsTorus.W_bot [ExpTheory] [GeometryTheory]
    {G : AGp (Sp k)} (h : G.IsTorus) :
    (single G.alg).W σ ℂ 1 1 = ⊥ := by
  have := h.good.connected s
  obtain ⟨ι,_,⟨c⟩⟩ := h
  let := Fintype.ofFinite ι
  refine bot_unique fun x hx => ?_
  rw [Submodule.mem_bot]
  let b := AddMonoidHom.mk'
    (fun f : G ⟶ G => pullB s ℂ 1 (singleMap f.alg) x)
    (fun f g => pullB_single_add σ f g x)
  have eq : b (𝟙 G) = x := by
    change pullS _ _ _ (singleMap (Hom.alg (𝟙 G))) x = x
    rw [id_alg, singleMap_id, pullS_id]; rfl
  rw [← eq, ← c.sum_proj_single, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hx' := pullB_mem_W (singleMap (c.single i).alg) hx
  have H : (single (GmGroup k).alg).W σ ℂ 1 1 = ⊥ := gm_W_bot σ
  rw [H, Submodule.mem_bot] at hx'
  change pullB _ _ _ (singleMap (Hom.alg (c.proj i ≫ c.single i))) x = 0
  rw [comp_alg, singleMap_comp]
  unfold pullB at hx' ⊢
  rw [pullS_comp, LinearMap.comp_apply, hx', map_zero]

end AGp

namespace OneMotive

variable [ExpTheory] [GeometryTheory] (M : OneMotive k)

lemma Z_W_zero {x} (hx : x ∈ M.cell.W σ ℂ 1 0)
    (v : M.Lat s) (hv : v.u = 0) : (M.bettiRule s).Z x v = 0 := by
  have := M.semi.good.connected s
  have := M.semi.good.smooth
  have := M.semi.qp
  obtain ⟨v,rfl⟩ := (Lambda.exact_incl_uLinear _ _ _ v).mp hv
  have h := pullB_mem_W (M.labels.cellIn M.u) hx
  rw [qp_W_bot _ _ _ (by decide), Submodule.mem_bot] at h
  refine (M.labels.comm_cellIn M.u s x _).symm.trans ?_
  rw [h, map_zero, LinearMap.zero_apply]

lemma Z_W_one {x} (hx : x ∈ M.cell.W σ ℂ 1 1)
    (v : M.Lat s) (hv : v.u = 0) (hp : M.semi.p.d s v.log = 0) :
    (M.bettiRule s).Z x v = 0 := by
  have := M.semi.good.connected s
  have := M.semi.torus.good.connected s
  obtain ⟨v,rfl⟩ := (Lambda.exact_incl_uLinear _ _ _ v).mp hv
  obtain ⟨v,rfl⟩ := (M.semi.seq.exact_dZ _ v).mp (Subtype.ext hp)
  have h := pullB_mem_W (singleMap M.semi.i.alg) (pullB_mem_W (M.labels.cellIn M.u) hx)
  rw [M.semi.torus.W_bot, Submodule.mem_bot] at h
  refine (M.labels.comm_cellIn M.u s x _).symm.trans ?_
  rw [← bettiRule_comm, h, map_zero, LinearMap.zero_apply]

end OneMotive

end OAI.NumberTheory.Transcendence
