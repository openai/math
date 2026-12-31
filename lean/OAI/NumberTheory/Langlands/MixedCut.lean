module

public import OAI.NumberTheory.Langlands.SplitGate
public import OAI.NumberTheory.Langlands.Panel.PanelBasic
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Mixed panel cuts

Exact compatibility with blockwise relations, hence also with morphisms and gradings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace RelA

variable {D : Ac} [Abel D] {X Y : D}

theorem Maps.push_projector {R : RelA X Y} {f : Mor X X} {g : Mor Y Y}
    (h : R.Maps R f g)
    (hf : f ≫ₐ f = f) (hg : g ≫ₐ g = g) :
    R.push f.range = (g.range ⊓ R.range) ⊔ R.mulVal := by
  refine le_antisymm ?_ (sup_le ?_ (mulVal_le_push ..))
  · rintro y ⟨_,⟨x,rfl⟩,hr⟩
    have hr' := h hr
    rw [← Mor.seq_apply, hf] at hr'
    have hu : g y ∈ g.range ⊓ R.range := ⟨⟨_,rfl⟩,⟨_,hr'⟩⟩
    have hv := R.sub_mem_mulVal hr hr'
    exact Sb.mem_sup.mpr ⟨_,hu,_,hv,by abel⟩
  · rintro _ ⟨⟨y,rfl⟩,x,hr⟩
    have hr' := h hr
    rw [← Mor.seq_apply, hg] at hr'
    exact ⟨_,⟨_,rfl⟩,hr'⟩

end RelA

namespace Panel

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {Ω : Type} (P : Panel Ω C D)
variable {ι κ : Type*} {X Y : C}

theorem rel_push_slice (R : RelA X Y) (x : BookPoint Ω) (t) :
    (P.J.relMap R).push (P.slice X x t) =
    (P.slice Y x t ⊓ (P.J.relMap R).range) ⊔ (P.J.relMap R).mulVal := by
  obtain ⟨_,_,p,z,rfl⟩ := x.exists_page
  rw [slice_point, slice_point]
  exact ((P.proj p z t).relMap_maps R).push_projector (P.laws.idem ..) (P.laws.idem ..)

theorem slice_stable (S : Split X ι) (x : BookPoint Ω) (t) :
    (P.J.splitMap S).Stable (P.slice X x t) := by
  intro i u h
  change (P.J.map (S.proj i)) u ∈ _
  have hi : _ ∈ (P.J.map (S.proj i)).push (P.slice X x t) := ⟨_,h,rfl⟩
  rw [push_slice] at hi
  exact hi.1

variable [Finite ι]

def mixedCut (S : Split X ι) (x : ι → BookPoint Ω) (t : ℝ) : Sb (P.J X) :=
  (P.J.splitMap S).mix (fun i => P.slice X (x i) t)

theorem mixedCut_stable (S : Split X ι) (x : ι → BookPoint Ω) (t) :
    (P.J.splitMap S).Stable (P.mixedCut S x t) := Split.stable_mix _ _

theorem mixedCut_map [Finite κ] (S : Split X ι) (f : ι → κ) (x : κ → BookPoint Ω) (t) :
    P.mixedCut (S.map f) x t = P.mixedCut S (x ∘ f) t := by
  unfold mixedCut
  rw [AF.splitMap_map]
  exact Split.map_mix _ _ fun _ => P.slice_stable S _ _

theorem mixedCut_const (S : Split X ι) (x : BookPoint Ω) (t) :
    P.mixedCut S (fun _ => x) t = P.slice X x t :=
  (P.slice_stable S _ _).mix_const

theorem push_mixedCut {S : Split X ι} {T : Split Y ι} {R : RelA X Y}
    (h : R.Blockwise S T) (x : ι → BookPoint Ω) (t) :
    (P.J.relMap R).push (P.mixedCut S x t) =
    (P.mixedCut T x t ⊓ (P.J.relMap R).range) ⊔ (P.J.relMap R).mulVal := by
  have H := P.J.relMap_blockwise h
  unfold mixedCut
  rw [H.push_mix (fun _ => P.slice_stable S _ _)]
  simp_rw [rel_push_slice]
  rw [Split.mix_sup _ (fun _ => (P.slice_stable T _ _).inf H.range) (fun _ => H.mulVal),
    Split.mix_inf, H.range.mix_const, H.mulVal.mix_const]

theorem mixedCut_splitGate (S : Split X ι) (x : ι → BookPoint Ω)
    (e : ι → Equiv.Perm Ω) (t) :
    (P.splitGate S e).hom.push (P.mixedCut S x t) =
    P.mixedCut S (fun i => (x i).comap (e i)) t := by
  change (AT.mix S (fun i => (P.gate (e i)).hom)).push _ = _
  unfold mixedCut AT.mix
  rw [Mor.mix_push _ (fun _ => P.slice_stable S _ _)]
  simp only [AI.hom_app, gate_slice]

theorem mor_push_mixedCut {S : Split X ι} {T : Split Y ι} {f : Mor X Y}
    (h : f.Blockwise S T) (x : ι → BookPoint Ω) (t) :
    (P.J.map f).push (P.mixedCut S x t) = P.mixedCut T x t ⊓ (P.J.map f).range := by
  simpa using P.push_mixedCut h.asRel x t

omit [Measured D] in
private theorem distMix {Z : D} (S : Split Z ι) (A : κ → ι → Sb Z)
    (h : ∀ i j, S.Stable (A i j)) (s : Finset κ) :
    (s.sup fun i => S.mix (A i)) = S.mix (fun j => s.sup fun i => A i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    simp_rw [Finset.sup_insert, ih]
    exact (S.mix_sup (h i) (fun j => Split.Stable.finset_sup (fun k _ => h k j))).symm

theorem gr_slice [Fintype κ] [LinearOrder κ] (G : Grading X Y κ)
    (x : BookPoint Ω) (t) :
    (P.exactJ.gradingMap G).grSub (P.slice X x t) = P.slice Y x t := by
  let H := P.exactJ.gradingMap G
  have hh (i : κ) :
      (H.cut i).push (P.slice X x t) = P.slice Y x t ⊓ H.split.block i := by
    have hp : (H.cut i).push (P.slice X x t) =
        (P.slice Y x t ⊓ (H.cut i).range) ⊔ (H.cut i).mulVal := P.rel_push_slice _ _ _
    rw [hp, H.range, H.mulVal, sup_bot_eq]
  change (Finset.univ.sup fun i => (H.cut i).push _) = _
  simp_rw [hh]
  exact (P.slice_stable G.split _ _).sup_block

theorem gr_mixedCut [Fintype κ] [LinearOrder κ] {S : Split X ι} {T : Split Y ι}
    {G : Grading X Y κ} (h : G.Blockwise S T) (x : ι → BookPoint Ω) (t) :
    (P.exactJ.gradingMap G).grSub (P.mixedCut S x t) = P.mixedCut T x t := by
  have hh := P.exactJ.gradingMap_blockwise h
  unfold mixedCut Grading.grSub
  simp_rw [fun i => (hh i).push_mix (fun j => P.slice_stable S (x j) t)]
  rw [distMix _ _ (fun i j => (hh i).stable_push (P.slice_stable S (x j) t))]
  exact congrArg (P.J.splitMap T).mix (funext fun _ => P.gr_slice G _ _)

omit [Measured D] in
private theorem sbErr (ℓ : Length D ℝ) {Z W : D} (R : RelA W Z) (A : Sb Z) :
    ℓ.sbDist ((A ⊓ R.range) ⊔ R.mulVal) A ≤ R.defect ℓ := by
  have h1 := ℓ.sbDist_sup_right R.mulVal ⊥ (A ⊓ R.range)
  rw [sup_bot_eq, ℓ.sbDist_comm _ ⊥, ℓ.sbDist_of_le bot_le, ℓ.sb_bot] at h1
  have h2 := ℓ.sbDist_inf_right R.range ⊤ A
  rw [inf_top_eq, ℓ.sbDist_of_le le_top, ℓ.sb_top] at h2
  refine (ℓ.sbDist_triangle _ (A ⊓ R.range) _).trans ((add_le_add h1 h2).trans ?_)
  have h := R.tgt_le_defect ℓ
  rw [RelA.rank] at h
  linarith

theorem push_mixedCut_error {S : Split X ι} {T : Split Y ι} {R : RelA X Y}
    (h : R.Blockwise S T) (x : ι → BookPoint Ω) (t) :
    dist ((P.J.relMap R).push (P.mixedCut S x t)) (P.mixedCut T x t) ≤
      R.defect (len C) := by
  rw [Sb.dist_eq, P.push_mixedCut h, ← P.scales_J.defect_eq]
  exact sbErr ..

theorem push_slice_error (R : RelA X Y) (x : BookPoint Ω) (t) :
    dist ((P.J.relMap R).push (P.slice X x t)) (P.slice Y x t) ≤
      R.defect (len C) := by
  rw [Sb.dist_eq, P.rel_push_slice, ← P.scales_J.defect_eq]
  exact sbErr ..

end Panel
end OAI.NumberTheory.Langlands
