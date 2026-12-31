module

public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.Mor.GapAdj

/-! Dense realization via rank. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.TFun
open scoped Ac
universe u

private lemma extend {A X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (f : A → X) (g : A → Y) (d : DenseRange f)
    (eqd : ∀ x y, dist (g x) (g y) = dist (f x) (f y)) :
    ∃ h : X → Y, Continuous h ∧ ∀ a, h (f a) = g a := by
  let := PseudoMetricSpace.induced f inferInstance
  have hf : Isometry f := Isometry.of_dist_eq (fun _ _ => rfl)
  have hg : Isometry g := Isometry.of_dist_eq eqd
  let e := hf.isUniformInducing.isDenseInducing d
  exact ⟨e.extend g,
    (uniformContinuous_uniformly_extend hf.isUniformInducing d hg.uniformContinuous).continuous,
    e.extend_eq hg.continuous⟩

variable {C D : Ac.{u}} [Tensor C] [Abel C]
    [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
    {F : TFun C D}

private lemma cyl (h : F.Exact) {X Y} (p : Sb X) :
    F.wireSys.ten.cyl Y (F.sub p) =
      F.sub ((p.incl ⊗ₐ aid Y).range) := by
  let W := F.wireSys
  have eqn : F.sub p = W.map p.incl ⊤ := by
    change _ = (F.map p.incl).push ⊤
    rw [Mor.push_top]
    rfl
  change W.ten.cyl Y _ = _
  rw [eqn, W.ten.cyl_map, W.ten.cyl_top, h.sub_range]
  exact Mor.push_top _

variable {E : Ac.{u}} [Abel E] [Tensor E] [Measured E] [TensorMeasured E]
    {G : TFun C E}

attribute [local instance] RankMetric.topologicalLattice

public theorem emb_of_dense [LengthComplete E] (f : F.Exact) (g : G.Exact)
    (d : ∀ X, DenseRange (F.sub (X := X)))
    (len_eq : ∀ X, len E (G X) = len D (F X)) :
    Nonempty (F.wireSys.Emb G.wireSys) := by
  have sb {X} (p : Sb X) : (len E).sb (G.sub p) = (len D).sb (F.sub p) :=
    ((len E).rk_monic (g.map_monic p.incl_monic)).trans
      ((len_eq _).trans ((len D).rk_monic (f.map_monic p.incl_monic)).symm)
  have dist' (X) (p q : Sb X) : dist (G.sub p) (G.sub q) = dist (F.sub p) (F.sub q) := by
    rw [Sb.dist_eq, Sb.dist_eq, Length.sbDist, Length.sbDist,
      ← g.sub_sup, ← g.sub_inf, ← f.sub_sup, ← f.sub_inf, sb, sb]
  choose H ct eqn using fun X => extend _ _ (d X) (dist' X)
  exact ⟨{
    app := H _
    app_top {_} := by
      change H _ ⊤ = ⊤
      rw [← F.sub_top, eqn, G.sub_top]
    app_bot {_} := by
      change H _ ⊥ = ⊥
      rw [← F.sub_bot, eqn, G.sub_bot]
    app_sup {X} := by
      change ∀ p q, H X (p ⊔ q) = H X p ⊔ H X q
      refine (d X).induction_on₂ (isClosed_eq ((ct _).comp continuous_sup)
        (((ct _).comp continuous_fst).sup ((ct _).comp continuous_snd))) ?_
      intro p q
      rw [← f.sub_sup, eqn, eqn, eqn, g.sub_sup]
    app_inf {X} := by
      change ∀ p q, H X (p ⊓ q) = H X p ⊓ H X q
      refine (d X).induction_on₂ (isClosed_eq ((ct _).comp continuous_inf)
        (((ct _).comp continuous_fst).inf ((ct _).comp continuous_snd))) ?_
      intro p q
      rw [← f.sub_inf, eqn, eqn, eqn, g.sub_inf]
    app_map a := by
      change ∀ p, H _ ((F.map a).push p) = (G.map a).push (H _ p)
      intro b
      refine (d _).induction_on b (isClosed_eq ((ct _).comp (F.map a).continuous_push)
        ((G.map a).continuous_push.comp (ct _))) ?_
      intro p
      rw [← f.sub_push, eqn, eqn, g.sub_push]
    app_pre a := by
      change ∀ p, H _ ((F.map a).pull p) = (G.map a).pull (H _ p)
      intro b
      refine (d _).induction_on b (isClosed_eq ((ct _).comp (F.map a).continuous_pull)
        ((G.map a).continuous_pull.comp (ct _))) ?_
      intro p
      rw [← f.sub_pull, eqn, eqn, g.sub_pull]
    app_cyl Y {X} := by
      change ∀ p : Sb (F X), H _ (F.wireSys.ten.cyl Y p) = G.wireSys.ten.cyl Y (H _ p)
      intro b
      refine (d X).induction_on b (isClosed_eq ((ct _).comp (F.wireSys.continuous_cyl Y))
        ((G.wireSys.continuous_cyl Y).comp (ct _))) ?_
      intro p
      rw [cyl f, eqn, eqn, cyl g]
    rk_app {X} := by
      change ∀ p, rk (H X p) = rk p
      intro b
      refine (d X).induction_on b (isClosed_eq (continuous_rk.comp (ct X)) continuous_rk) ?_
      intro p
      rw [eqn]
      exact sb p
  }⟩

end OAI.NumberTheory.Langlands.TFun
