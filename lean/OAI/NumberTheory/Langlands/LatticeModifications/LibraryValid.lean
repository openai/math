module

public import OAI.NumberTheory.Langlands.LatticeModifications.KitRep.Library
import OAI.NumberTheory.Langlands.SGBasic

/-!
# Coherence of physical multiplication
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab
open scoped Ac SG

section

variable {G H : SG} (F : SGFun G H) {A B C D E Z : G}

private theorem assoc {v : GA (A ⋄₉ B) D} {w : GA (B ⋄₉ C) E}
    {m : GA (D ⋄₉ C) Z} {n : GA (A ⋄₉ E) Z}
    (h : v ⊗₉ GA.id C ≫₉ m = GA.assoc A B C ≫₉ GA.id A ⊗₉ w ≫₉ n) :
    (F.mul A B ≫₉ F.map v) ⊗₉ GA.id (F C) ≫₉ F.mul _ _ ≫₉ F.map m =
    GA.assoc _ _ _ ≫₉ GA.id (F A) ⊗₉ (F.mul B C ≫₉ F.map w) ≫₉ F.mul _ _ ≫₉ F.map n := by
  simp only [GA.seq_tensor_id, GA.id_tensor_seq, GA.seq_assoc]
  rw [ra₉% F.mul_nat_left, ra₉% F.mul_nat_right]
  simp only [← F.map_seq]
  rw [h, F.map_seq, ra₉% F.assoc]

private theorem braid {v : GA (A ⋄₉ B) C} {w : GA (B ⋄₉ A) C}
    (h : v = GA.braid A B ≫₉ w) :
    F.mul _ _ ≫₉ F.map v = GA.braid (F A) (F B) ≫₉ F.mul _ _ ≫₉ F.map w := by
  rw [h, F.map_seq, ra₉% F.braid]

private theorem lunit {u : GA G.one A} {m : GA (A ⋄₉ B) B}
    (h : u ⊗₉ GA.id B ≫₉ m = GA.lUnit B) :
    (F.unit ≫₉ F.map u) ⊗₉ GA.id (F B) ≫₉ F.mul _ _ ≫₉ F.map m = GA.lUnit (F B) := by
  rw [GA.seq_tensor_id, GA.seq_assoc, ra₉% F.mul_nat_left, ← F.map_seq, h, F.lunit]

private theorem runit {u : GA G.one B} {m : GA (A ⋄₉ B) A}
    (h : GA.id A ⊗₉ u ≫₉ m = GA.rUnit A) :
    GA.id (F A) ⊗₉ (F.unit ≫₉ F.map u) ≫₉ F.mul _ _ ≫₉ F.map m = GA.rUnit (F A) := by
  rw [GA.id_tensor_seq, GA.seq_assoc, ra₉% F.mul_nat_right, ← F.map_seq, h, F.runit]

end

variable {K : LabelKit} {N : Ac.{0}} [Tensor N] (R : KitRep K N)
  {α : Type} [DecidableEq α] (f : α → Lab K)
  {A B C D E : Finset α}

namespace stack

theorem assoc_merge {H : Finset α}
    (h : CatWords A B D) (j : CatWords D C H)
    (k : CatWords B C E) (l : CatWords A E H) :
    ((merge f h).prod (.refl _)).trans (merge f j) =
      (Gate.assoc _ _ _).trans (((Gate.refl _).prod (merge f k)).trans (merge f l)) := by
  refine Gate.ext fun ⟨⟨x, y⟩, z⟩ => ext f fun i hi => ?_
  change get f (merge f j (merge f h (x,y), z)) i hi =
    get f (merge f l (x, merge f k (y,z))) i hi
  rcases Finset.mem_union.mp (j.eq.ge hi) with hd | hc
  · rw [get_merge_left _ _ _ hd]
    rcases Finset.mem_union.mp (h.eq.ge hd) with ha | hb
    · rw [get_merge_left _ _ _ ha, get_merge_left _ _ _ ha]
    · rw [get_merge_right _ _ _ hb, get_merge_right _ _ _ (k.left hb), get_merge_left _ _ _ hb]
  · rw [get_merge_right _ _ _ hc, get_merge_right _ _ _ (k.right hc), get_merge_right _ _ _ hc]

theorem braid_merge (h : CatWords A B C) :
    merge f h = (Gate.swap _ _).trans (merge f h.symm) := by
  refine Gate.ext fun ⟨x, y⟩ => ext f fun i hi => ?_
  change _ = get f (merge f h.symm (y,x)) i hi
  rcases Finset.mem_union.mp (h.eq.ge hi) with ha | hb
  · rw [get_merge_left _ _ _ ha, get_merge_right _ _ _ ha]
  · rw [get_merge_right _ _ _ hb, get_merge_left _ _ _ hb]

theorem lunit_merge (h : CatWords ∅ A A) :
    ((unit f).prod (.refl _)).trans (merge f h) = Gate.unitProd _ := by
  refine Gate.ext fun x => ext f fun i hi => get_merge_right _ h (unit f x.1, x.2) hi

theorem runit_merge (h : CatWords A ∅ A) :
    ((Gate.refl _).prod (unit f)).trans (merge f h) = Gate.prodUnit _ := by
  refine Gate.ext fun x => ext f fun i hi => get_merge_left _ h (x.1, unit f x.2) hi

end stack

theorem KitRep.valid (F : Finset α) : (R.lib f).Valid F where
  unit_iso := (R.stackUnit f).hom_isIso
  braid h _ := by
    rw [lib_mul _ _ h, lib_mul _ _ h.symm]
    exact congrArg (IsoA.hom (C := N)) (braid R (stack.braid_merge f h))
  assoc {A B C D E H} h j k l _ := by
    rw [lib_mul _ _ h, lib_mul _ _ j, lib_mul _ _ k, lib_mul _ _ l]
    exact congrArg (IsoA.hom (C := N)) (assoc R (stack.assoc_merge f h j k l))
  lunit {A} _ := by
    have h : CatWords ∅ A A := ⟨by simp, by simp⟩
    rw [lib_mul _ _ h]
    exact congrArg (IsoA.hom (C := N)) (lunit R (stack.lunit_merge f h))
  runit {A} _ := by
    have h : CatWords A ∅ A := ⟨by simp, by simp⟩
    rw [lib_mul _ _ h]
    exact congrArg (IsoA.hom (C := N)) (runit R (stack.runit_merge f h))

omit [DecidableEq α] in
private theorem unit_agree {f g : (∅ : Finset α) → Lab K} (h : f = g) :
    ArrowEq ((IsoA.hom (C := N)) (R.unit ≫₉ R.map (packNil f)))
      ((IsoA.hom (C := N)) (R.unit ≫₉ R.map (packNil g))) := by
  cases h; exact .rfl

private theorem mul_agree (h : CatWords A B C) {f g : C → Lab K} (e : f = g) :
    ArrowEq ((IsoA.hom (C := N)) (R.mul _ _ ≫₉ R.map (packMerge h f)))
      ((IsoA.hom (C := N)) (R.mul _ _ ≫₉ R.map (packMerge h g))) := by
  cases e; exact .rfl

theorem KitRep.agrees {f g : α → Lab K} {F : Finset α}
    (h : ∀ i ∈ F, f i = g i) : (R.lib f).Agrees F (R.lib g) where
  obj {A} ha := congrArg (fun f : A → Lab K => R.wire (pack f))
    (show branch f A = branch g A from funext fun i => h i (ha i.2))
  unit := unit_agree R (show branch f ∅ = branch g ∅ from funext fun i => isEmptyElim i)
  mul {_ _ C} k hc := by
    rw [lib_mul _ _ k, lib_mul _ _ k]
    exact mul_agree R k (show branch f C = branch g C from funext fun i => h i (hc i.2))

end OAI.NumberTheory.Langlands.LatticeModifications
