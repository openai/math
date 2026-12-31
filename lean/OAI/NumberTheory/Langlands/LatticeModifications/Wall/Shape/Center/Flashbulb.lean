module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteBlink
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Harrier
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Shaft

/-! # The blink coefficients have no translation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable (c : S.Center) {T : Trait S} {n : ℕ+} {l : ℕ}

lemma harrier_blink (hl : 0 < (l : ℕ∞))
    (sz : R.p^(n : ℕ) + 1 ≤ l) (hT : T.Clips n)
    (ha : IsAffine (Kite.air T l).arr) :
    (c.harrier T n hl).Blink T := by
  refine ⟨wick S l,QC.Sec.ext fun _ _ => map_zero (core.proj R.p _).hom,fun i => ?_⟩
  obtain ⟨D,⟨e⟩⟩ := ha
  obtain ⟨m,e0,h⟩ := c.ink_comb sz hT (e.hom.app (𝟙 _)) (some i)
  let r (j) : (QC.unit (Spec D)).Sec :=
    ⟨fun a => ConcreteCategory.hom (a : D ⟶ _) (m (some j)), by rintro _ _ _ _ _ rfl; rfl⟩
  refine ⟨fun j => (r j).pull e.inv,?_⟩
  intro A _ a d
  dsimp only
  intro hd
  let f : D ⟶ A := e.inv.app a
  have hf := h f
  dsimp only at hf
  have he : (Kite.air T l).arr.map f (e.hom.app (𝟙 D)) = a := by
    erw [← e.hom.naturality]
    exact congrArg (·.app a) e.inv_hom_id
  erw [he] at hf
  have hm := hf d hd.le
  rw [Fintype.sum_option,e0 (by simp),show f 0 = 0 from map_zero f.hom,zero_mul,zero_add] at hm
  exact hm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
