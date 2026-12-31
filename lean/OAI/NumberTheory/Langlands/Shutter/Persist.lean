module

public import OAI.NumberTheory.Langlands.Shutter.Complete
public import OAI.NumberTheory.Langlands.RankMonoHom

/-! Transport shutters through grading, e.g. specialization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Shutter

variable {C D : Ac} [Abel C] [Abel D] {X : C} {Y : D}
  [Ranked (Sb X)] [Ranked (Sb Y)]

/-- The binary splitting survives a grading. -/
def Persists (a : Shutter X) (f : RankMono (Sb X) (Sb Y)) :=
  IsCompl (f a.lit) (f a.dim)

variable {a b : Shutter X} {f : RankMono (Sb X) (Sb Y)} {U : Sb X}

lemma persists_of_inf (h : f a.lit ⊓ f a.dim = ⊥) : a.Persists f := by
  refine ⟨disjoint_iff.mpr h,codisjoint_iff.mpr ?_⟩
  simpa using ((f.map_sup_iff_map_inf a.lit a.dim).mpr (by simp [h])).symm

lemma persists_of_sup (h : f a.lit ⊔ f a.dim = ⊤) : a.Persists f := by
  refine persists_of_inf ?_
  simpa using ((f.map_sup_iff_map_inf a.lit a.dim).mp (by simp [h])).symm

lemma persists_hom (g : RankHom (Sb X) (Sb Y)) (a : Shutter X) :
    a.Persists g.toRankMono :=
  persists_of_inf (by simp only [RankHom.toRankMono_apply,←map_inf, lit_inf_dim,map_bot])

namespace Persists

lemma bot (f : RankMono (Sb X) (Sb Y)) : (⊥ : Shutter X).Persists f :=
  persists_of_inf (by simp)

lemma top (f : RankMono (Sb X) (Sb Y)) : (⊤ : Shutter X).Persists f :=
  persists_of_inf (by simp)

def after (p : a.Persists f) : Shutter Y := ⟨_,_,p⟩
@[simp] lemma after_lit (p : a.Persists f) : p.after.lit = f a.lit := rfl
@[simp] lemma after_dim (p : a.Persists f) : p.after.dim = f a.dim := rfl

lemma compl (p : a.Persists f) : aᶜ.Persists f := p.after.split.symm

lemma map_pieces (p : a.Persists f) {V} (u : U ≤ a.lit) (v : V ≤ a.dim) :
    f (U ⊔ V) = f U ⊔ f V := by
  apply (f.map_sup_iff_map_inf ..).mpr
  rw [le_bot_iff.mp ((inf_le_inf u v).trans a.lit_inf_dim.le),RankMono.map_bot]
  exact (le_bot_iff.mp
    ((inf_le_inf (f.monotone u) (f.monotone v)).trans p.after.lit_inf_dim.le)).symm

lemma map_sup (p : a.Persists f) (h : a.Keeps U) :
    f (a.lit ⊔ U) = f a.lit ⊔ f U := by
  refine le_antisymm ?_ (sup_le (f.monotone le_sup_left) (f.monotone le_sup_right))
  have k : a.lit ⊔ U ≤ a.lit ⊔ (a.dim ⊓ U) :=
    sup_le le_sup_left (h.split.ge.trans (sup_le_sup inf_le_left le_rfl))
  refine (f.monotone k).trans ?_
  rw [p.map_pieces le_rfl inf_le_left]
  exact sup_le_sup le_rfl (f.monotone inf_le_right)

lemma map_inf (p : a.Persists f) (h : a.Keeps U) :
    f (a.lit ⊓ U) = f a.lit ⊓ f U :=
  (f.map_sup_iff_map_inf ..).mp (p.map_sup h)

lemma keeps (p : a.Persists f) (h : a.Keeps U) : p.after.Keeps (f U) := by
  apply keeps_of_split
  rw [after_lit,after_dim,← p.map_inf h]
  have d : f (a.dim ⊓ U) = f a.dim ⊓ f U := p.compl.map_inf h.compl
  rw [← d,←p.map_pieces inf_le_left inf_le_left,h.split]

lemma compat (p : a.Persists f) (q : b.Persists f) (h : a.Compat b) :
    p.after.Compat q.after :=
  ⟨p.keeps h.1,p.keeps h.2⟩

lemma both (p : a.Persists f) (q : b.Persists f) (h : a.Compat b) :
    h.both.Persists f := by
  have d : f (a.dim ⊔ b.dim) = _ := p.compl.map_sup h.2.compl
  rw [Persists,Compat.both_lit,Compat.both_dim,p.map_inf h.1,d]
  exact (p.compat q h).both.split

lemma either (p : a.Persists f) (q : b.Persists f) (h : a.Compat b) :
    h.either.Persists f :=
  (p.compl.both q.compl h.compl_left.compl_right).compl

end Persists

variable [RankCC (Sb X)] [RankCC (Sb Y)]
attribute [local instance] Ranked.completeLattice Ranked.metricSpace
open scoped RankMetric

namespace Cohere

open Topology.Langlands

variable {ι : Type*} {g : ι → Shutter X}

lemma map_iSup (h : Cohere g) (p : ∀ i, (g i).Persists f) :
    f (⨆ i, (g i).lit) = ⨆ i, f (g i).lit := by
  classical
  have c : Continuous f := (LipschitzWith.of_dist_le_mul
    (K:=⟨_, f.scale_nonneg⟩) (fun _ _ => f.rdist_le ..)).continuous
  refine tendsto_nhds_unique_of_eventuallyEq
    ((c.tendsto _).comp (tendsto_finset_sup _)) (tendsto_finset_sup _)
    (.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert,(p i).map_sup,ih]
    rw [Finset.sup_eq_iSup]
    exact keeps_iSup fun j => keeps_iSup fun _ => (h i j).1

lemma join_persists (h : Cohere g) (p : ∀ i, (g i).Persists f) :
    h.join.Persists f := by
  have k : Cohere (fun i => (p i).after) := fun _ _ => Persists.compat _ _ (h ..)
  apply persists_of_inf
  rw [join_lit,h.map_iSup p,join_dim]
  exact le_bot_iff.mp <| (inf_le_inf le_rfl
    (le_iInf fun i => f.monotone (iInf_le _ i))).trans k.join.lit_inf_dim.le

end OAI.NumberTheory.Langlands.Shutter.Cohere
