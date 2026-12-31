module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChartStamp

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat
variable (b : SetFlat S)

structure Ink (b : SetFlat S) (D : Setting R) (r : Reed S) where
  σ : D.Stone → r.Y b.H
  lc : IsLocallyConstant σ
  base d : r.base.app (σ d) = (S.forget le_top).app b.x
  overlap (P : Prism R.k) (f f' : b.H ⟶ P.R) (j : R.JAll)
    (a : S.Actor ⊤ P.R) (ha : a.Fits 0) :
    b.inspector.map f' = j • ha.actInspector (b.inspector.map f) →
    ∀ d, r.Y.map f' (σ d) = r.act.act (Actor.lower le_top a)
      (r.Y.map f (σ (op j • d))) (ha.lower _)

lemma pattern_reads (q : Scan D r) :
    b.Reads (D := D) (r := r) (b.pattern q) := by
  have lc := IsLocallyConstant.iff_isOpen_fiber.mpr (q.lc b.inspector)
  refine ⟨lc.range_finite.subset (Set.range_comp_subset_range _ _),
    fun y => D.plaques.diagram_preimage_mem (lc.isClopen_fiber y),
    fun _ => q.base _ _, ?_⟩
  intro P f f' j a ha h d
  unfold pattern
  rw [q.map,q.map,(b.match_iff ..).mp h,q.shift,q.reframe,D.plaques.diagram_smul]

lemma diagram_eq {α : Type*} {u v : D.Stone → α}
    (hu : IsLocallyConstant u) (hv : IsLocallyConstant v)
    (h : ∀ d, u (D.plaques.diagram d) = v (D.plaques.diagram d)) :
    ∀ d, u d = v d := by
  intro d
  obtain ⟨i,g,s⟩ := D.plaques.denseRange_diagram.exists_mem_open
    ((hu {_}).inter (hv {_})) ⟨d,rfl,rfl⟩
  exact (Eq.symm g).trans ((h i).trans s)

private lemma prolong {α : Type*} {u : D.D → α}
    (fin : (Set.range u).Finite) (ok : ∀ y, u ⁻¹' {y} ∈ D.plaques.large) :
    ∃ v : D.Stone → α, IsLocallyConstant v ∧ ∀ d, v (D.plaques.diagram d) = u d := by
  choose W cl eq using fun y => D.plaques.exists_lift (ok y)
  have iffW y d : D.plaques.diagram d ∈ W y ↔ u d = y :=
    Set.ext_iff.mp (eq y) d
  have := fin.fintype
  have cover (d : D.Stone) : d ∈ ⋃ y : Set.range u, W y :=
    D.plaques.denseRange_diagram.induction_on d
      (isClosed_iUnion_of_finite fun _ => (cl _).isClosed)
      (fun i => Set.mem_iUnion.mpr ⟨⟨_,i,rfl⟩,(iffW ..).mpr rfl⟩)
  choose v mem using fun d => Set.mem_iUnion.mp (cover d)
  refine ⟨fun d => v d, IsLocallyConstant.iff_isOpen_fiber.mpr ?_,
    fun d => ((iffW ..).mp (mem _)).symm⟩
  intro y
  convert (cl y).isOpen using 1
  ext d
  change (v d).val = y ↔ _
  refine ⟨by rintro rfl; exact mem d,fun h => ?_⟩
  obtain ⟨i,g,s⟩ := D.plaques.denseRange_diagram.exists_mem_open
    ((cl _).isOpen.inter (cl _).isOpen) ⟨d,mem d,h⟩
  exact ((iffW ..).mp g).symm.trans ((iffW ..).mp s)

lemma Reads.ink {σ : D.D → r.Y b.H} (h : b.Reads (D := D) (r := r) σ) :
    ∃ c : Ink b D r, ∀ d, c.σ (D.plaques.diagram d) = σ d := by
  obtain ⟨v,lc,e⟩ := prolong h.finite h.fibers
  refine ⟨⟨v,lc,diagram_eq (lc.comp r.base.app) (IsLocallyConstant.const _) ?_,?_⟩, e⟩
  · intro d; exact (congrArg _ (e d)).trans (h.base d)
  · intro P f f' j a ha m
    refine diagram_eq (lc.comp (r.Y.map f')) ((lc.comp_continuous
      (continuous_const_smul (op j))).comp (fun y => r.act.act _
        (r.Y.map f y) (ha.lower le_top))) ?_
    intro d
    simp only [← D.plaques.diagram_smul,e]
    exact h.overlap P f f' j a ha ((b.match_iff ..).mpr m) d

end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
