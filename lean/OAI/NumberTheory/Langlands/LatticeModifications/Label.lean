module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Sector
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.ColoringTint

/-!
# Postmark sector criterion on fields
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space _root_.CategoryTheory uBranch Set

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {w : List (Step n E)} (c : Mosaic w)
variable {a t l : ℕ} (r : MarkRange w a t l)
variable (h : palette.Wrap (pieceProject p k σ w a t l))
variable (z : Postmark p k n σ a)

private lemma lift_field {X Y : Space k} {f : X ⟶ Y} (hf : ClosedImm f)
    {A : CommAlgCat.{0} k} (hA : IsField A) (x : Y A) (t : PrimeSpectrum A)
    (q : point x t ∈ range (ptMap f)) :
    ∃ y, f.app y = x := by
  let := hA.toField
  have r : Reduced (Spec A) := by
    intro B g
    have i : (red (Spec A) univ).mem (𝟙 A) := (mem_red_iff _).mpr (fun _ => trivial)
    simpa using! (red (Spec A) univ).map g i
  obtain ⟨s,e⟩ := hf.exists_lift r (ofPoint x) (by
    rw [range_ptMap_ofPoint]
    exact range_subset_iff.mpr fun t' => Subsingleton.elim t t' ▸ q)
  exact ⟨s.app (𝟙 _), by erw [← comp_app,e]; simp⟩

omit [Finite E] in
private lemma peg_inj {A : CommAlgCat.{0} k} :
    Function.Injective (bounded.last p k σ ([] : List (Step n E)) a).app (α := pegs p k n σ a A) := by
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  have g : (chain.tgt p k _).app x.1.1 = (chain.tgt p k _).app y.1.1 :=
    congrArg Subtype.val e
  rw [chain.tgt_nil] at g
  change Hom.app (𝟙 (chain p k ([] : List (Step n E)))) x.1.1 = Hom.app (𝟙 (chain p k ([] : List (Step n E)))) y.1.1
  rw [← chain.src_nil,comp_app,comp_app,g]

omit [Finite E] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Postmark.zero_eq (x y : Postmark p k n σ 0) : x = y :=
  peg_inj (Subtype.ext (Eq.trans
    (Within.zero.mp ((bounded.last ..).app x).property)
    (Within.zero.mp ((bounded.last ..).app y).property).symm))


variable [Pristine p k n E] [PostmarkAPI p k n E]

set_option backward.isDefEq.respectTransparency.types false in
lemma chroma_iff {A : CommAlgCat.{0} k} (hA : IsField A)
    (x : palette (pieceProject p k σ w a t l) Unit A)
    (b : PrimeSpectrum A)
    (focus : ptMap (palette.proj _ _) (point x b) ∈ range (ptMap (c.lid p k σ l))) :
    point x b ∈ c.chroma r h z ↔
      ∃ d, palette.Picked x d () ∧
        (pb.snd .. ≫ bounded.last ..).app d = (z.peg ≫ bounded.last ..).app () := by
  constructor
  · intro ht
    obtain ⟨y,rfl⟩ := lift_field (c.patch r h z).closed hA x b ht
    exact ⟨_,h.picked ((c.glance r z).app y), by
      rw [glance,comp_app (c.select ..), ← comp_app (c.glimpse ..), ← peek_last _ _ _ _ r,comp_app,comp_app,
        ← comp_app (c.select r z), ← (c.sector_pb r z).w]
      rfl⟩
  · rintro ⟨d,pick,addr⟩
    obtain ⟨z',mem⟩ := c.chroma_cover r h focus (pick.cap b)
    obtain ⟨y,rfl⟩ := lift_field (c.patch r h z').closed hA x b mem
    have ed := (pick.unique hA (h.picked ((c.glance r z').app y))).1
    subst d

    rw [glance,comp_app (c.select ..), ← comp_app (c.glimpse ..), ← peek_last _ _ _ _ r,comp_app,comp_app] at addr
    let y' : c.sector r z A := ⟨((),(c.select r z').app y), (peg_inj addr).symm⟩
    exact ⟨point y' b, by rw [ptMap_point]; rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
