module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.Spec
import OAI.NumberTheory.Langlands.WireSys.FlagSpec
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Promoting records

A passive specialization of wire systems needn't preserve intersection.
It does preserve an *already consistent* script record: multi-slot
values are forced by assembly (rectangle of slots), and the remaining
constraints are inclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply

namespace Ordinary

variable {K : Ac.{0}} [Tensor K] {b : Book K Sigil}
  (hb : ∀ W, b.Strong W) {S T : WireSys K}


private lemma divide (w : Sigils) (ne : w ≠ ∅) (many : ¬ Single w) :
    ∃ a c : Sigils, CatWords a c w ∧ a ⊂ w ∧ c ⊂ w ∧
      Disjoint a.forget.slots c.forget.slots := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  let s (j : Sigil) := j.1.slot
  obtain ⟨j, hj, hji⟩ : ∃ j ∈ w, s j ≠ s i := by
    by_contra! h
    apply many
    unfold Single Badges.slots Sigils.forget
    rw [Finset.image_image, Finset.card_eq_one]
    refine ⟨s i, Finset.Subset.antisymm ?_ ?_⟩
    · intro k hk
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_singleton.mpr (h _ hq)
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hi)
  let p j := s j = s i
  refine ⟨w.filter p, w.filter (fun j => ¬ p j),
    ⟨Finset.disjoint_filter_filter_not .., Finset.filter_union_filter_not_eq ..⟩,
    ⟨Finset.filter_subset .., fun h => hji (Finset.mem_filter.mp (h hj)).2⟩,
    ⟨Finset.filter_subset .., fun h => (Finset.mem_filter.mp (h hi)).2 rfl⟩, ?_⟩
  simp only [Badges.slots, Sigils.forget, Finset.image_image]
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨b, hb, e⟩ := Finset.mem_image.mp hk'
  exact (Finset.mem_filter.mp hb).2 (e.trans (Finset.mem_filter.mp ha).2)

include hb

lemma On.specialize [S.Independent] [T.Independent]
    (f : S.Spec T) {W} {x : ∀ w, S.pred (b.v w)} (h : On b S W x) :
    On b T W (fun w => f.sp (x w)) := by
  let y := fun w => f.sp (x w)
  intro w hw
  have le : y w ≤ bound b T w y := by
    apply (Ordinary.le_bound b T).mpr
    intro a ha
    refine (f.mono (h.span hb ha.1 hw)).trans_eq ?_
    have cat : CatWords a (w \ a) w :=
      ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset ha.1⟩
    unfold Book.spanCut
    exact (f.sp_map_iso ((hb W).mul_iso cat hw).iso _).trans
      (congrArg (T.map (b.mul _ _ _)) (f.sp_cyl ..))
  classical
  change (if Single w then y w ⊓ bound b T w y else _) = y w
  split
  · exact inf_eq_left.mpr le
  rename_i many
  refine le_antisymm ?_ le
  by_cases ne : w = ∅
  · rw [ne]; simp [y, h.empty]
  obtain ⟨a,c,cat,ha,hc,dis⟩ := divide w ne many
  have u := (Ordinary.le_bound b T).mp (le_refl (bound b T w y))
  refine (le_inf (u a ha) (u c hc)).trans_eq ?_
  rw [Book.spanCut_inf_eq T hb cat]
  symm
  unfold y
  rw [h.assemble hb cat dis hw]
  exact (f.sp_map_iso ((hb W).mul_iso cat hw).iso _).trans
    (congrArg (T.map (b.mul _ _ _)) (f.sp_rect ..))

end Ordinary

namespace Tender
open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {M N : WireSys B.N}

def sendPlan (μ : M.Spec N) (p : (B.script S M).Plan) :
    (B.script S N).Plan :=
  fun w => μ.sp (p w)

def sendRecord (μ : M.Spec N) (p : (B.script S M).Record) :
    (B.script S N).Record :=
  ⟨p.tray, sendPlan μ p.plan, p.scale⟩

variable {I : Type} {U : UFrame I}

def promote (μ : M.Spec N) (p : ((B.script S M).theme I).Records) :
    ((B.script S N).theme I).Records :=
  fun i => sendRecord μ (p i)

variable [M.Independent] [N.Independent]

theorem sendPlan_on (μ : M.Spec N) (hb : ∀ w, (B.lib S).Strong w)
    {p : (B.script S M).Plan} {w}
    (hp : p.On w) : (sendPlan μ p).On w :=
  (Ordinary.role_iff _ _).mpr
    (Ordinary.On.specialize hb μ ((Ordinary.role_iff _ _).mp hp))

end Tender
end OAI.NumberTheory.Langlands.LatticeModifications
