module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reprises
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.SlabBill
import OAI.NumberTheory.Langlands.BUP.Summable.TakeCalc

/-!
# Cartage of admitted, repeating fees
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Rail

open _root_.CategoryTheory DG Filter

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {V : L.Venue} {W : M.Venue}

  {a : V.Rail N} {b : W.Rail N} {U : UFrame I}
  {r : V.C ⟶ (mix U fun _ => V).C} {s : W.C ⟶ (mix U fun _ => W).C}
  {p p' : V.C.Obj → ℂ} {q : W.C.Obj → ℂ}

lemma Cartage.trans {μ : Type} {G : Lab μ} {X : G.Venue} {c : X.Rail N}
    [BookLaw] [Price.InitialAPI] [CurtainLaw N]
    {t : X.C ⟶ (mix U fun _ => X).C} {f : V.C ⟶ W.C} {g : W.C ⟶ X.C}
    (h : Cartage a b U r s f) (k : Cartage b c U s t g) :
    Cartage a c U r t (f ≫ g) := by
  have := h.iso
  have := k.iso
  refine ⟨h.slab.comp k.slab, inferInstance, h.out.trans k.out, ?_⟩
  rw [IsIso.inv_comp]
  exact k.back.trans h.back

variable [BookLaw] [Fabric N] [U.CI]

omit [BookLaw] in
lemma solvent (U : UFrame I) [U.CI] (ha : a.Warm) (hp : p ∈ a.ribbon) :
    Solvent U (fun _ => V) (fun _ => p) := by
  obtain ⟨charge,k,funds⟩ := Fabric.through ha hp
  obtain ⟨_, e⟩ := ha
  obtain ⟨finite,d,bench⟩ := a.staffed e
  exact ⟨⟨inferInstance, finite,d,.of_forall (fun _ => bench)⟩,
    .of_forall (fun _ => charge),k,.of_forall (fun _ => funds)⟩

lemma Reprises.zero (ha : a.Warm) : Reprises a U r 0 := by
  have hp := a.ribbon.zero_mem
  have st := solvent U ha hp
  refine ⟨ha,hp,st,?_⟩
  have : pool U (fun _ => V) (fun _ => 0) = 0 :=
    st.summable.take_zero st.valid (.of_forall fun _ => rfl)
  rw [bill,this]
  rfl

lemma Reprises.add (h : Reprises a U r p) (k : Reprises a U r p') :
    Reprises a U r (p+p') := by
  have hp := a.ribbon.add_mem h.ribbon k.ribbon
  have st := solvent U h.warm hp
  refine ⟨h.warm,hp,st,?_⟩
  have e : pool U (fun _ => V) (fun _ => p+p') =
      pool U (fun _ => V) (fun _ => p) + pool U (fun _ => V) (fun _ => p') :=
    st.summable.take_add st.valid h.sleeve.solvent.summable k.sleeve.solvent.summable
      (.of_forall fun _ => rfl)
  rw [bill,e]
  exact congrArg₂ (· + ·) h.sleeve.eq k.sleeve.eq

lemma Reprises.smul (h : Reprises a U r p) (c : ℂ) : Reprises a U r (c • p) := by
  have hp := a.ribbon.smul_mem c h.ribbon
  have st := solvent U h.warm hp
  refine ⟨h.warm,hp,st,?_⟩
  have e : pool U (fun _ => V) (fun _ => c • p) =
      c • pool U (fun _ => V) (fun _ => p) :=
    st.summable.take_smul st.valid h.sleeve.solvent.summable tendsto_const_nhds
      (.of_forall fun _ => rfl)
  rw [bill,e]
  exact congrArg (c • ·) h.sleeve.eq

variable [Price.InitialAPI] {f : V.C ⟶ W.C}

lemma Cartage.pull (h : Cartage a b U r s f)
    (hq : Reprises b U s q) : Reprises a U r (f.pull q) := by
  have hp := h.out.pull hq.ribbon
  have st := solvent U h.out.left hp
  exact ⟨h.out.left,hp,st,
    (congrArg _ hq.sleeve.eq).trans
      (st.slab_bill hq.sleeve.solvent h.slab (.of_forall fun _ => rfl))⟩

lemma Cartage.transfer (h : Cartage a b U r s f)
    (cq : IsCharge (C := W.C.triCat) q) (e : f.pull q = p) :
    Reprises a U r p ↔ Reprises b U s q := by
  have := h.iso
  subst p
  refine ⟨?_, h.pull⟩
  intro hp
  have hq := h.back.pull hp.ribbon
  rw [← cq.pull_comp, IsIso.inv_hom_id, cq.pull_id] at hq
  have st := solvent U h.out.right hq
  refine ⟨h.out.right,hq,st,?_⟩
  have eq := hp.sleeve.eq.trans
    (hp.sleeve.solvent.slab_bill st h.slab (.of_forall fun _ => rfl)).symm
  have r := congrArg (DMap.pull (inv f)) eq
  have cb : IsCharge (C := W.C.triCat) (bill U (fun _ => W) s (fun _ => q)) :=
    st.charge.pull s
  rwa [← cq.pull_comp, ← cb.pull_comp, IsIso.inv_hom_id, cq.pull_id, cb.pull_id] at r

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Rail
