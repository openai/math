module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
public import OAI.NumberTheory.Langlands.WireSys.Emb.Convergence
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Group of lifts of an action along an embedding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

namespace RightAct

open Filter Topology

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}
  {G : Type*} [Group G] (a : S.RightAct G) (e : S.Emb T)

/-- The group of all lifts of elements of G to the larger system. -/
@[ext]
structure Lift where
  g : G
  iso : T.Emb T
  surjective : iso.Surjective
  comm : iso.comp e = e.comp (a.act g)

namespace Lift

variable {a e}

theorem iso_app (k : a.Lift e) (p : S.pred X) : k.iso (e p) = e (a.act k.g p) := by
  rw [← Emb.comp_app, k.comm]; rfl

instance : Group (a.Lift e) where
  one := ⟨1, .id T, (fun _ p => ⟨p, rfl⟩), by rw [act_one]; rfl⟩
  mul k l := ⟨k.g * l.g, l.iso.comp k.iso, by
    intro X p
    obtain ⟨_, rfl⟩ := l.surjective p
    rename_i q
    obtain ⟨_, rfl⟩ := k.surjective q
    exact ⟨_, rfl⟩, by
    apply Emb.ext
    intro X p
    simp only [Emb.comp_app, iso_app, act_mul_app]⟩
  inv k := ⟨k.g⁻¹, k.iso.inv k.surjective, k.iso.inv_surjective k.surjective, by
    apply Emb.ext
    intro X p
    apply k.iso.injective
    rw [Emb.comp_app, Emb.app_inv, Emb.comp_app, iso_app, act_act_inv]⟩
  one_mul k := Lift.ext (one_mul k.g) rfl
  mul_one k := Lift.ext (mul_one k.g) rfl
  mul_assoc k l m := Lift.ext (mul_assoc k.g l.g m.g) rfl
  inv_mul_cancel k := Lift.ext (inv_mul_cancel k.g) (Emb.comp_inv k.iso k.surjective)

@[simp] theorem g_one : (1 : a.Lift e).g = 1 := rfl
@[simp] theorem g_mul (k l : a.Lift e) : (k*l).g = k.g * l.g := rfl
@[simp] theorem g_inv (k : a.Lift e) : (k⁻¹).g = k.g⁻¹ := rfl

@[simp] theorem iso_one : (1 : a.Lift e).iso = .id T := rfl
@[simp] theorem iso_mul (k l : a.Lift e) : (k*l).iso = l.iso.comp k.iso := rfl
theorem iso_inv (k : a.Lift e) : (k⁻¹).iso = k.iso.inv k.surjective := rfl

@[simp] theorem inv_iso (k : a.Lift e) (p : T.pred X) : k.iso ((k⁻¹).iso p) = p :=
  Emb.app_inv k.iso k.surjective p

variable [TopologicalSpace G]

instance : TopologicalSpace (a.Lift e) :=
  .induced (fun k => (k.g, k.iso)) inferInstance

theorem isEmbedding : IsEmbedding (fun k : a.Lift e => (k.g, k.iso)) :=
  ⟨⟨rfl⟩, fun _ _ h => Lift.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

instance [T2Space G] : T2Space (a.Lift e) := isEmbedding.t2Space

theorem continuous_g : Continuous fun k : a.Lift e => k.g := isEmbedding.continuous.fst

theorem continuous_iso : Continuous fun k : a.Lift e => k.iso := isEmbedding.continuous.snd

theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → a.Lift e} {k} :
    Tendsto f l (𝓝 k) ↔ Tendsto (fun i => (f i).g) l (𝓝 k.g) ∧
      Tendsto (fun i => (f i).iso) l (𝓝 k.iso) := by
  refine ⟨fun h => ⟨(continuous_g.tendsto k).comp h,
    (continuous_iso.tendsto k).comp h⟩, fun h => ?_⟩
  exact isEmbedding.tendsto_nhds_iff.mpr (h.1.prodMk_nhds h.2)

instance [IsTopologicalGroup G] : IsTopologicalGroup (a.Lift e) where
  continuous_mul :=
    isEmbedding.continuous_iff.mpr <|
      (((continuous_g.comp continuous_fst).mul (continuous_g.comp continuous_snd))).prodMk
        (Emb.continuous_comp (continuous_iso.comp continuous_snd)
          (continuous_iso.comp continuous_fst))
  continuous_inv := by
    refine continuous_iff_continuousAt.mpr fun k => tendsto_iff.mpr
      ⟨(continuous_g.inv.tendsto _), Emb.tendsto_iff.mpr ?_⟩
    intro X p
    rw [tendsto_iff_dist_tendsto_zero]
    have h := (Emb.tendsto_iff.mp (continuous_iso.tendsto k)) ((k⁻¹).iso p)
    rw [inv_iso, tendsto_iff_dist_tendsto_zero] at h
    refine h.congr fun l => ?_
    rw [dist_comm _ p, ← l.iso.dist_app ((l⁻¹).iso p), inv_iso]

end Lift

/-- Lift-group action. -/
def actLift : T.RightAct (a.Lift e) where
  act k := k.iso
  act_one := rfl
  act_mul _ _ := rfl

variable [TopologicalSpace G]

theorem isContinuous_actLift : (a.actLift e).IsContinuous :=
  continuous_act_iff.mp Lift.continuous_iso

/-- Projection of lifts. -/
def projLift : a.Lift e →ₜ* G where
  toFun k := k.g
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Lift.continuous_g

variable {a}

/-- For properness of the projection it suffices to show the locus with convergent images
is full whenever the base point converges. If T is complete, the locus is attainment
closed, so enough to test generators there. -/
theorem IsContinuous.proper_projLift (ha : a.IsContinuous) [IsTopologicalGroup G]
    (h : ∀ (𝒰 : Ultrafilter (a.Lift e)) (g : G),
      Tendsto Lift.g 𝒰.toFilter (𝓝 g) →
        Emb.convergenceLocus 𝒰.toFilter Lift.iso = ⊤) :
    IsProperMap (a.projLift e) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨Lift.continuous_g, ?_⟩
  intro 𝒰 g hg
  change Tendsto Lift.g 𝒰.toFilter (𝓝 g) at hg
  obtain ⟨i, hi⟩ := Emb.exists_limit _ _ (h _ _ hg)
  have hg' : Tendsto Lift.g (𝒰.map Inv.inv).toFilter (𝓝 g⁻¹) :=
    tendsto_map'_iff.mpr hg.inv
  obtain ⟨j, hj⟩ := Emb.exists_limit _ _ (h _ _ hg')
  have hj' : Tendsto (fun k => (k⁻¹).iso) 𝒰.toFilter (𝓝 j) := tendsto_map'_iff.mp hj
  have hs : i.Surjective := by
    intro X p
    refine ⟨j p, tendsto_nhds_unique (Emb.tendsto_apply hi (Emb.tendsto_iff.mp hj' p)) ?_⟩
    simp only [Lift.inv_iso]; exact tendsto_const_nhds
  have hc : i.comp e = e.comp (a.act g) := by
    refine tendsto_nhds_unique (Emb.tendsto_comp hi tendsto_const_nhds) ?_
    simp only [Lift.comm]
    exact Emb.tendsto_comp tendsto_const_nhds ((ha.continuous_act.tendsto _).comp hg)
  let k : a.Lift e := ⟨g, i, hs, hc⟩
  have hk : Tendsto id 𝒰.toFilter (𝓝 k) := Lift.tendsto_iff.mpr ⟨hg, hi⟩
  exact ⟨k, rfl, hk⟩

end RightAct
end OAI.NumberTheory.Langlands.WireSys
