module

public import OAI.NumberTheory.Langlands.Shutter.Basic
public import OAI.NumberTheory.Langlands.RankHomLimit
public import OAI.NumberTheory.Langlands.LengthRanked

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shutter

open Topology.Langlands
open scoped Ac _root_.Topology
open Filter

variable {C : Ac} [Abel C] {X : C}
variable [Ranked (Sb X)] [RankCC (Sb X)]
attribute [local instance] Ranked.completeLattice Ranked.metricSpace
variable {a b : Shutter X} {ι : Sort*}

lemma cast_iSup (a : Shutter X) (u : ι → Sb X) :
    a.castOn (⨆ i, u i) = ⨆ i, a.castOn (u i) := a.iris.gc.l_iSup

lemma keeps_iSup {u : ι → Sb X} (h : ∀ i, a.Keeps (u i)) : a.Keeps (⨆ i, u i) := by
  rw [Keeps,cast_iSup]
  exact iSup_mono h

lemma keeps_iInf {u : ι → Sb X} (h : ∀ i, a.Keeps (u i)) : a.Keeps (⨅ i, u i) :=
  le_iInf fun i => (a.cast_mono (iInf_le _ _)).trans (h i)

variable {α : Type*} {f : α → Shutter X}

open scoped RankMetric

lemma join_aux (h : ∀ i j, (f i).Compat (f j))
    {U : Sb X} (k : ∀ i, (f i).Keeps U) :
    IsCompl (⨆ i, (f i).lit) (⨅ i, (f i).dim) ∧
    (⨆ i, (f i).lit) ⊓ U ⊔ (⨅ i, (f i).dim) ⊓ U = U := by
  classical
  let l (s : Finset α) := s.sup (fun i => (f i).lit)
  let d (s : Finset α) := s.inf (fun i => (f i).dim)
  have hl : Tendsto l atTop (𝓝 _) := tendsto_finset_sup _
  have hd : Tendsto d atTop (𝓝 (⨅ i, (f i).dim)) :=
    tendsto_finset_sup (L:=(Sb X)ᵒᵈ) (fun i => (f i).dim)
  have ex (s) : ∃ a : Shutter X, a.lit = l s ∧ a.dim = d s ∧
      a.Keeps U ∧ ∀ i, a.Compat (f i) := by
    induction s using Finset.induction with
    | empty =>
      exact ⟨⊥,by simp [l],by simp [d], keeps_lit_le bot_le, fun _ => compat_of_le bot_le⟩
    | insert i s _ ih =>
      obtain ⟨a,hl',hd',hk,ha⟩ := ih
      refine ⟨(ha i).symm.either, by simp [l,hl'], by simp [d,hd'],
        (ha i).symm.either_keeps (k i) hk, fun j =>
        ⟨(ha i).symm.either_keeps (h i j).1 (ha j).1,
         (ha i).symm.either_keeps (h i j).2 (ha j).2⟩⟩
  refine ⟨⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩, ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hl.inf_nhds hd) tendsto_const_nhds (.of_forall fun s => ?_)
    obtain ⟨a,h1,h2,-⟩ := ex s
    simp only [← h1,← h2,lit_inf_dim]
  · refine tendsto_nhds_unique_of_eventuallyEq (hl.sup_nhds hd) tendsto_const_nhds (.of_forall fun s => ?_)
    obtain ⟨a,h1,h2,-⟩ := ex s
    simp only [← h1,← h2,lit_sup_dim]
  · refine tendsto_nhds_unique_of_eventuallyEq
      ((hl.inf_nhds tendsto_const_nhds).sup_nhds (hd.inf_nhds tendsto_const_nhds))
      tendsto_const_nhds (.of_forall fun s => ?_)
    obtain ⟨a,h1,h2,h3,-⟩ := ex s
    simp only [← h1,← h2,h3.split]

abbrev Cohere (f : α → Shutter X) := ∀ i j, (f i).Compat (f j)

namespace Cohere
variable (h : Cohere f)

def join : Shutter X := ⟨_,_,(join_aux h fun _ => keeps_top _).1⟩

@[simp] lemma join_lit : h.join.lit = ⨆ i, (f i).lit := rfl
@[simp] lemma join_dim : h.join.dim = ⨅ i, (f i).dim := rfl

lemma le_join (i) : f i ≤ h.join := ⟨le_iSup (fun i => (f i).lit) i, iInf_le (fun i => (f i).dim) i⟩

lemma join_keeps {U} (k : ∀ i, (f i).Keeps U) : h.join.Keeps U :=
  keeps_of_split (join_aux h k).2.ge

lemma join_compat (k : ∀ i, (f i).Compat a) : h.join.Compat a :=
  ⟨h.join_keeps (fun i => (k i).1), h.join_keeps (fun i => (k i).2)⟩

omit [Ranked (Sb X)] [RankCC (Sb X)] in
lemma compl (h : Cohere f) : Cohere (fun i => (f i)ᶜ) :=
  fun i j => (h i j).compl_left.compl_right

def meet : Shutter X := h.compl.joinᶜ

@[simp] lemma meet_lit : h.meet.lit = ⨅ i, (f i).lit := rfl
@[simp] lemma meet_dim : h.meet.dim = ⨆ i, (f i).dim := rfl

lemma meet_keeps {U} (k : ∀ i, (f i).Keeps U) : h.meet.Keeps U :=
  (h.compl.join_keeps fun i => (k i).compl).compl

lemma meet_compat (k : ∀ i, (f i).Compat a) : h.meet.Compat a :=
  ⟨h.meet_keeps (fun i => (k i).1), h.meet_keeps (fun i => (k i).2)⟩

end Cohere

omit [Ranked (Sb X)] [RankCC (Sb X)] in
lemma Keeps.inf_sup_lit {U V} (h : a.Keeps U) (k : a.Keeps V) :
    U ⊓ (a.lit ⊔ V) = U ⊓ a.lit ⊔ U ⊓ V := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  refine (a.le_cast_sup _).trans <| sup_le_sup
    (le_inf ((a.cast_mono inf_le_left).trans h) (a.cast_lit _))
    (le_inf ((aᶜ.cast_mono inf_le_left).trans h.compl) ((aᶜ.cast_mono inf_le_right).trans ?_))
  rw [cast_sup, (cast_eq_bot (a:=aᶜ) (U:=a.lit)).mpr le_rfl, bot_sup_eq]
  exact k.compl

lemma inf_iSup_lit (h : Cohere f) {U} (k : ∀ i, (f i).Keeps U) :
    U ⊓ (⨆ i, (f i).lit) = ⨆ i, U ⊓ (f i).lit := by
  classical
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inf_nhds (tendsto_finset_sup _)) (tendsto_finset_sup _) (.of_forall fun s => ?_)
  simp only
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert,(k i).inf_sup_lit,ih]
    rw [Finset.sup_eq_iSup]
    exact keeps_iSup fun j => keeps_iSup fun _ => (h i j).1


lemma le_by_cast (h : Cohere f) {U V} (u : U ≤ ⨆ i, (f i).lit)
    (k : ∀ i, (f i).Keeps V) (e : ∀ i, (f i).castOn U ≤ V) : U ≤ V := by
  have k' i : (f i).castOn (U ⊔ V) ≤ V := by
    rw [cast_sup]
    exact sup_le (e i) (k i)
  refine (le_inf (le_sup_left (b:=V)) u).trans ?_
  rw [inf_iSup_lit h fun i => (k' i).trans le_sup_right]
  exact iSup_le fun i => by
    rw [inf_comm]
    exact ((f i).inf_cast _).trans (k' i)

end OAI.NumberTheory.Langlands.Shutter
