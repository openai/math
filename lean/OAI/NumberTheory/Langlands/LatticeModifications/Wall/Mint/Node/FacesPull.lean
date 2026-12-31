module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Faces
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Map.Strict.ZPull
import OAI.NumberTheory.Langlands.AG.EOCut

/-! # Naturality of facing -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open _root_.CategoryTheory AG Space locus

variable {k : Type} [Field k]
variable {X Y : Node k}

namespace Map

open Langlands

variable (u : Map X Y) {s t}

private lemma pre (e : ptMap u.f ⁻¹' t = s) :
    ptMap (EO.change_map u.f e) ⁻¹' (Y.onSet t).cap =
      ptMap (incl s) ⁻¹' ptMap u.f ⁻¹' Y.cap := by
  apply Set.ext
  intro x
  change ptMap (incl _) _ ∈ Y.cap ↔ _
  simp only [Set.mem_preimage, ← ptMap_comp,(EO.change u.f e).w]

def onSet (e : ptMap u.f ⁻¹' t = s) : Map (X.onSet s) (Y.onSet t) where
  f := EO.change_map u.f e
  map := EO.subMap u.map e
  sub := by rw [pre]; exact Set.preimage_mono u.sub

variable {u}

lemma Strict.onSet (h : u.Strict) (e : ptMap u.f ⁻¹' t = s) : (u.onSet e).Strict := by
  unfold Strict at h
  exact (u.pre e).trans (congrArg _ h)

lemma onSet_ff (h : u.map.FF) (e : ptMap u.f ⁻¹' t = s) : (u.onSet e).map.FF :=
  by
    refine GD.Map.FF.of_trans ?_ (GD.ff_restrict Y.gd (incl t))
    exact (GD.ff_restrict _ (incl s)).trans h

lemma onSet_zar (h : ZarSurj u.f) (e : ptMap u.f ⁻¹' t = s) : ZarSurj (u.onSet e).f := by
  intro A y
  refine (h ((incl t).app y)).mono ?_
  rintro B φ ⟨x,hx⟩
  rw [← (incl t).naturality] at hx
  obtain ⟨z,i,_⟩ := (EO.change u.f e).exists_app _ _ hx.symm
  exact ⟨z,i⟩

end Map

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
  [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k] [WK.StackAPI k]
variable {u : Map X Y} {e : EStamp Y.gd} {d : EStamp X.gd}

lemma pull_tack (h : u.Strict) (g : (e.pull u.map).Same d)
    (s : ptMap u.f ⁻¹' e.supp = d.supp) (α : (Y.onSet e.supp).E) :
    u.pull (tack e α) = tack d ((u.onSet s).pull α) := by
  let := eAPI k
  rw [h.pull_eq,(h.onSet s).pull_eq]
  unfold tack
  erw [EO.pull_bind Y.support e.support (Y.onSet e.supp).support _ _ _ s
    (h.onSet s) Set.Subset.rfl,
    EO.pull_euler e.closed_supp, EO.euler_same g _ Set.Subset.rfl]
  rfl

variable {n : ℕ} {α β : Y.E}

lemma Faces.pull (r : Faces e n α β) (h : u.Strict) (g : (e.pull u.map).Same d) :
    Faces d n (u.pull α) (u.pull β) := by
  let := eAPI k
  have s : ptMap u.f ⁻¹' e.supp = d.supp := by rw [← EStamp.pull_supp u.map e]; exact g.supp
  obtain ⟨κ,v,b⟩ := r
  refine ⟨(u.onSet s).pull κ, ?_, ?_⟩
  · rw [(h.onSet s).pull_eq]
    exact v.pull _ _
  rw [← pull_tack h g,b,Map.pull_part,map_sub u.pull]

lemma faces_pull_iff (h : u.Strict) (g : (e.pull u.map).Same d) (ff : u.map.FF)
    (hz : ZarSurj u.f) :
    Faces d n (u.pull α) (u.pull β) ↔ Faces e n α β := by
  let := eAPI k
  refine ⟨?_,fun r => r.pull h g⟩
  have s : ptMap u.f ⁻¹' e.supp = d.supp := by rw [← EStamp.pull_supp u.map e]; exact g.supp
  rintro ⟨κ,v,b⟩
  have w := (h.onSet s).pull_bij (Map.onSet_ff ff s) (Map.onSet_zar hz s)
  obtain ⟨κ,rfl⟩ := w.surjective κ
  refine ⟨κ, ?_, (h.pull_bij ff hz).injective ?_⟩
  · have k : EO.part (n-1) κ = κ :=
      w.injective (by rw [Map.pull_part,v.part_self (X.onSet d.supp).closed])
    rw [← k]
    exact EO.part_degree (Y.onSet e.supp).closed _ _
  rw [pull_tack h g s,b,Map.pull_part,map_sub u.pull]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
