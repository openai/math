module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Liftable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.Mor.MonicOn
import OAI.NumberTheory.Langlands.RelDegree
import OAI.NumberTheory.Langlands.RelA.RelABasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Moving relations by isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RelA

open scoped Ac

variable {C : Ac} [Abel C] {X Y X' Y' : C}

/-- Joint push of a relation on its two endpoints. -/
def byEnds (r : RelA X Y) (f : Mor X X') (g : Mor Y Y') : RelA X' Y' :=
  f.asRel.flip ≫ᵣ r ≫ᵣ g.asRel

theorem sb_byEnds (r : RelA X Y) (f : Mor X X') (g : Mor Y Y') :
    (r.byEnds f g).sb = (bip.map f g).push r.sb := by
  rw [byEnds, ← prod_push, ← Mor.asRel_bip_map, asRel_push]

theorem dom_byEnds (r : RelA X Y) (f : Mor X X') (g : Mor Y Y') :
    (r.byEnds f g).dom = f.push r.dom := by
  rw [byEnds, dom_seq, pull_flip, dom_seq, dom_asRel, pull_top, asRel_push]

theorem mulVal_byEnds (r : RelA X Y) {f : Mor X X'} (hf : f.Monic) (g : Mor Y Y') :
    (r.byEnds f g).mulVal = g.push r.mulVal := by
  rw [byEnds, ← seq_assoc, mulVal_seq, asRel_push, mulVal_seq, mulVal_flip, ker_asRel, hf.ker,
    push_bot]

end OAI.NumberTheory.Langlands.RelA

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y X' Y' : C}

namespace Mor

variable {f : Mor X X'}

theorem Monic.onSb (hf : f.Monic) (S : Sb X) : f.MonicOn S := by
  simp [MonicOn, hf.ker]

variable [Measured C]

theorem Monic.dist_push_eq (hf : f.Monic) (S T : Sb X) :
    dist (f.push S) (f.push T) = dist S T :=
  (hf.onSb ⊤).dist_push le_top le_top

theorem IsIso.len_push_quot (hf : f.IsIso) (S : Sb X) :
    len C (f.push S).quot = len C S.quot := by
  have hr : (len C).sb (f.push S) = (len C).sb S := (hf.monic.onSb S).rk_push
  apply add_left_cancel (a := (len C).sb S)
  rw [(len C).sb_add_quot S, ← hr, (len C).sb_add_quot]
  exact (len C).iso hf.iso.symm

end Mor

theorem RelA.dist_sb_byEnds [Measured C] {f : Mor X X'} {g : Mor Y Y'}
    (hf : f.IsIso) (hg : g.IsIso) (r s : RelA X Y) :
    dist (r.byEnds f g).sb (s.byEnds f g).sb = dist r.sb s.sb := by
  rw [sb_byEnds, sb_byEnds]
  exact (bip.iso hf.iso hg.iso).hom_isIso.monic.dist_push_eq ..

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith}
variable (A B A' B' : ∀ i, (R i).Bundle)

/-- Criterion for graph recovery is invariant under integral isomorphisms. -/
theorem liftable_byEnds_iff (r : ∀ i, RelA (A i).gen (B i).gen)
    {f : ∀ i, Mor (A i).obj (A' i).obj} {g : ∀ i, Mor (B i).obj (B' i).obj}
    (hf : ∀ i, (f i).IsIso) (hg : ∀ i, (g i).IsIso) :
    Liftable U A' B' (fun i =>
      (r i).byEnds ((A i).map (A' i) (f i)) ((B i).map (B' i) (g i))) ↔ Liftable U A B r := by
  let s := fun i => (r i).byEnds ((A i).map (A' i) (f i)) ((B i).map (B' i) (g i))
  change Liftable U A' B' s ↔ _
  have ff (i) := Bundle.map_isIso _ _ (hf i)
  have gg (i) := Bundle.map_isIso _ _ (hg i)
  have hd (i) : (R i).rank (s i).dom.quot = (R i).rank (r i).dom.quot := by
    simp only [s, RelA.dom_byEnds]
    exact (ff i).len_push_quot (r i).dom
  have hu (i) : (R i).rank (s i).mulVal.obj = (R i).rank (r i).mulVal.obj := by
    simp only [s, RelA.mulVal_byEnds _ (ff i).monic]
    exact ((gg i).monic.onSb (r i).mulVal).rk_push
  have hx (i) : ((A' i).bip (B' i)).d (s i).sb = ((A i).bip (B i)).d (r i).sb := by
    simp only [s, RelA.sb_byEnds]
    rw [← Bundle.map_bip_map]
    exact Bundle.d_map_iso ((A i).bip (B i)) ((A' i).bip (B' i))
      (bip.iso (hf i).iso (hg i).iso) (r i).sb
  have hy (i) : (A' i).deg = (A i).deg := (R i).deg_iso (hf i).iso.symm
  constructor
  · rintro ⟨a,b,c⟩
    simp only [hd] at a
    simp only [hu] at b
    simp only [hx, hy] at c
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨by simpa only [hd], by simpa only [hu], by simpa only [hx, hy]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
