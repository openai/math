module

public import OAI.NumberTheory.Langlands.Low.Door.Generic
public import OAI.NumberTheory.Langlands.WireSys.Sub
import OAI.CategoryTheory.Langlands.GenDist
import OAI.CategoryTheory.Langlands.ReductionTensor

/-! # Generic subsystem -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [LengthComplete C] [Subsingleton (Eval C)]
namespace Door

variable {D : Cloud} [D.Central] {F : TFun D.N (FB C)}
  (L : Door D F) {d : ℝ} {X Y : D.N}

open Filter Topology

lemma genOn_top (X) : L.GenOn (⊤ : Sb (gen C (F X))) := by
  intro d hd
  rw [genRed_top]
  exact L.on_top hd X

lemma genOn_bot (X) : L.GenOn (⊥ : Sb (gen C (F X))) := by
  intro d hd
  rw [genRed_bot]
  exact L.on_bot hd X

variable {L} {u v : Sb (gen C (F X))}

lemma GenOn.cyl (hu : L.GenOn u) (Y) : L.GenOn ((genPort F).cyl Y u) := by
  intro d hd
  have he : genRed d ((genPort F).cyl Y u) = (port F hd).cyl Y (genRed d u) :=
    Porthole.Spec.cyl (genSpec F hd) u Y
  rw [he]
  exact (hu d hd).cyl Y

lemma GenOn.tensor {v : Sb (gen C (F Y))} (hu : L.GenOn u) (hv : L.GenOn v) :
    L.GenOn (((gen C).map (F.mul X Y).hom).push (u.tensor v)) := by
  intro d hd
  rw [genRed_push (F.mul X Y).hom_isIso.strictMono, genRed_tensor]
  exact (hu d hd).rectangle (hv d hd)

variable [LengthComplete D.C]

lemma GenOn.sup (hu : L.GenOn u) (hv : L.GenOn v) : L.GenOn (u ⊔ v) :=
  L.genOn_of_near _ (fun d h => (hu d h).sup (hv d h)) (sublinear_sup_genRed u v)

lemma GenOn.inf (hu : L.GenOn u) (hv : L.GenOn v) : L.GenOn (u ⊓ v) :=
  L.genOn_of_near _ (fun d h => (hu d h).inf (hv d h)) (sublinear_inf_genRed u v)

lemma GenOn.push (hu : L.GenOn u) (f : Mor X Y) : L.GenOn (((gen C).map (F.map f)).push u) :=
  L.genOn_of_near _ (fun d h => (hu d h).push f) (sublinear_push_genRed (F.map f) u)

lemma GenOn.pull (hu : L.GenOn u) (f : Mor Y X) : L.GenOn (((gen C).map (F.map f)).pull u) :=
  L.genOn_of_near _ (fun d h => (hu d h).pull f) (sublinear_pull_genRed (F.map f) u)

variable (L)

lemma closed_genOn (X) : IsClosed {u : Sb (gen C (F X)) | L.GenOn u} := by
  simp only [GenOn, Set.ofPred_forall]
  refine isClosed_iInter fun d => isClosed_iInter fun hd => ?_
  have h : LipschitzWith (⟨max d 0,le_max_right ..⟩ : NNReal)
      (fun u : Sb (gen C (F X)) => genRed d u) :=
    LipschitzWith.of_dist_le_mul ((genRedMono d (F X)).rdist_le)
  exact (L.closed_on hd X).preimage h.continuous

/-- Subsystem of recognized generic cuts. -/
def genSub : (genPort F).sys.Sub where
  mem := L.GenOn
  top := L.genOn_top _
  bot := L.genOn_bot _
  sup := GenOn.sup
  inf := GenOn.inf
  map f _ h := h.push f
  pre f _ h := h.pull f
  cyl Y _ _ h := h.cyl Y

end Door
end OAI.NumberTheory.Langlands.Low
