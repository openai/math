import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.IntervalCases

/-!
Unique horn fillers give an addition law on based homotopy classes. In degrees at least two it is
commutative, and the alternating sum of the faces of a filling vanishes.
-/

/-! ## Relations on simplex faces -/

namespace OAI.Topology.HomotopyGroup

open Function Set
noncomputable section
variable {Y : Type}

def puncturedRow (F : ℕ → ℕ → Y) (i : ℕ) := fun j : ℕ => if j < i then F i j else F i (j+1)

abbrev InBlock (o m i : ℕ) := o ≤ i ∧ i < o+m

def replaceBlock (v : ℕ→ Y) (o m : ℕ) (r : ℕ→Y) (i : ℕ) : Y :=
  if InBlock o m i then r (i-o) else v i

lemma replaceBlock_add (v : ℕ→ Y) {o m : ℕ} (x : ℕ→Y) {i : ℕ} (h : i < m) :
    replaceBlock v o m x (o+i) = x i := by
  have k : InBlock o m (o+i) := ⟨by omega, by omega⟩; simp [replaceBlock, k]

lemma replaceBlock_outside {v : ℕ→Y} {o m : ℕ} {x : ℕ →Y} {i} (w : ¬ InBlock o m i) :
    replaceBlock v o m x i = v i := by
  rw [replaceBlock, ite_eq_right w]

lemma replaceBlock_inside {v : ℕ→Y} {o m : ℕ} {x : ℕ →Y} {i} (w : InBlock o m i) :
    replaceBlock v o m x i = x (i-o) :=
  ite_eq_left w

structure FillingRelation (Y : Type) (k : ℕ) where
 basepoint : Y
 Fills : (ℕ→ Y) → Prop
 fills_congr {x y} (r : ∀ i < k, x i = y i) : Fills x ↔ Fills y
 uniqueFiller (x) (v : ℕ) (h : v < k) : ∃! y : Y, Fills (Function.update x v y)
 fills_const : Fills (fun _ => basepoint)
 fills_adjacent (i : ℕ) (k : i+2 ≤ k) (f : Y) : Fills (replaceBlock (fun _ => basepoint) i 2 (fun _ => f))
 fills_missing_row (f : ℕ→ℕ→Y) (u : ∀ i, ∀ j, i ≤ k→j ≤ k→f i j = f j i) (i : ℕ) (b : i ≤ k) (h : ∀ j ≤ k, i ≠ j→Fills (puncturedRow f j)) : Fills (puncturedRow f i)

namespace FillingRelation
variable {k : ℕ} (p : FillingRelation Y k)

def constBasepoint (_ : ℕ) := p.basepoint

variable (b : ℕ → ℕ → Y) (v : ℕ → Y) (m h o : ℕ)

private def blockMatrix (i j : ℕ) : Y := if InBlock o (m+1) i then
    if InBlock o (m+1) j then b (i-o) (j-o) else if InBlock (o+h) 2 i then v
      (if j < i then j else j-1) else p.basepoint
    else if InBlock o (m+1) j then if InBlock (o+h) 2 j then v (if i < j then i else i-1) else
      p.basepoint else p.basepoint
local notation "Y₀" => blockMatrix p b v m h o
private lemma blockMatrix_symm (u : ∀ i ≤ m, ∀ j ≤ m, b i j = b j i) i j : Y₀ i j = Y₀ j i := by
 unfold blockMatrix; split_ifs <;> (try rfl); apply u <;> unfold InBlock at * <;> omega

def insideRow (i : ℕ) :=
  replaceBlock (if InBlock h 2 i then v else p.constBasepoint) o m (puncturedRow b i)

lemma puncturedRow_inside (i j : ℕ) (t : i ≤ m) :
    puncturedRow Y₀ (o+i) j = insideRow p b v m h o i j := by
 let l := blockMatrix p b v m h o; have k : InBlock o (m+1) (o+i):= ⟨by omega,by omega⟩; have K : InBlock (o+h) 2 (o+i) ↔ InBlock h 2 i:= by unfold InBlock; omega
 by_cases w : InBlock o m j
 · unfold insideRow; rw [replaceBlock_inside w]; unfold puncturedRow blockMatrix; obtain ⟨w, z⟩ := w; split_ifs <;> (unfold InBlock at *; try omega) <;> congr 1 <;> omega
 by_cases t : j < o+i <;> unfold puncturedRow insideRow <;> rw [replaceBlock_outside w];
 · rw [ite_eq_left t, blockMatrix, ite_eq_left k, ite_eq_right (by unfold InBlock at *; omega)]; split_ifs <;> (try rfl) <;> tauto
 rw [ite_eq_right t, blockMatrix, ite_eq_left k, ite_eq_right (by unfold InBlock at *; omega)]; split_ifs <;> (try rfl) <;> (unfold InBlock at *; omega)

private def pairOffset (i : ℕ) := if i < o then o+h-1 else o+h

private def outsideRow (i : ℕ) :=
  replaceBlock p.constBasepoint (pairOffset h o i) 2 (fun _ => v (if i < o then i else i-1))

lemma puncturedRow_outside (i j : ℕ) (w : h < m) (t : ¬ InBlock o (m+1) i) :
    puncturedRow Y₀ i j = outsideRow p v h o i j := by
 unfold puncturedRow blockMatrix outsideRow pairOffset replaceBlock; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> omega

lemma fills_insideRow (u : ∀ i ≤ m, ∀ j ≤ m, b i j = b j i) (q : o+m ≤ k) (w : h < m) (i)
    (t : i ≤ m) (D : ∀ j ≤ m, i ≠ j → p.Fills (insideRow p b v m h o j)) :
    p.Fills (insideRow p b v m h o i) := by
 apply (p.fills_congr (fun j _ => puncturedRow_inside p b v m h o i j t)).1; apply p.fills_missing_row Y₀ (fun i j _ _ => blockMatrix_symm p b v m h o u i j) _ (by omega); intro x k e; by_cases r : InBlock o (m+1) x
 · obtain ⟨s,t⟩:=r; have a : x-o ≤ m:= by omega
   have l := D (x-o) a (by omega); apply p.fills_congr (x := puncturedRow Y₀ x) _ |>.2 l; intro j k; convert puncturedRow_inside p b v m h o (x-o) j a using 2; omega
 apply (p.fills_congr (fun j _ => puncturedRow_outside p b v m h o x j w r)).2; apply p.fills_adjacent; unfold pairOffset InBlock at *; split_ifs <;> omega

lemma fills_zero_block (u : ∀ i ≤ m, ∀ j ≤ m, b i j = b j i) (q : o+m ≤ k) (w : 0 < m) (i)
    (t : i ≤ m) (h : ∀ j ≤ m, i ≠ j→ p.Fills (replaceBlock p.constBasepoint o m
        (puncturedRow b j))) :
    p.Fills (replaceBlock p.constBasepoint o m (puncturedRow b i)) := by
 have F (j) : insideRow p b p.constBasepoint m 0 o j=replaceBlock p.constBasepoint o m (puncturedRow b j):= by simp only [insideRow, ite_self]
 apply (p.fills_congr (fun q t => congrFun (F i) q)).1; exact fills_insideRow p b p.constBasepoint m 0 o u q w i t (fun j t k => F j ▸ h j t k)

end FillingRelation
end

end OAI.Topology.HomotopyGroup

namespace OAI.Topology.HomotopyGroup

open Function Set
noncomputable section
variable {Y : Type} {k : ℕ}

namespace FillingRelation
variable (p : FillingRelation Y k)

lemma filler_unique {f g} {i} (l : i < k) (e : p.Fills f) (u : p.Fills g)
    (b : ∀ j < k, i ≠ j→ f j = g j) :
    f i = g i := by
 have w := p.uniqueFiller f i l; apply w.unique; rw [Function.update_eq_self]; exact e; apply (p.fills_congr _).1 u; intro j t; by_cases v : i = j; subst j; simp; rw [Function.update_of_ne (Ne.symm v)]; exact (b j t v).symm

lemma fills_replaceBlock_congr (x y : ℕ→Y) {o n} (f g : ℕ→ Y) (F : ∀ i < k,¬ InBlock o n i→ x i =
      y i) (G : ∀ i < n, f i = g i) :
    p.Fills (replaceBlock x o n f) ↔ p.Fills (replaceBlock y o n g) :=
  p.fills_congr
    (fun i
      t => by by_cases l : InBlock o n i; rw [replaceBlock_inside l, replaceBlock_inside l, G (i-o) (by obtain ⟨i, j⟩ := l; omega)]; rw [replaceBlock_outside l, replaceBlock_outside l, F i t l])

lemma fills_block_congr {o m} (v f g : ℕ→ Y) (l : ∀ i < m, f i = g i) :
    p.Fills (replaceBlock v o m f) ↔ p.Fills (replaceBlock v o m g) :=
  fills_replaceBlock_congr p v v f g (fun _ _ _ => rfl) l

variable (o : ℕ) (h : o+3 ≤ k)

def tripleValues (x y z : Y) (i : ℕ) : Y := if i = 0 then x else if i = 1 then y else z

lemma replace_triple_apply (x y z : Y) (v : ℕ→ Y) :
    replaceBlock v o 3 (tripleValues x y z) o = x ∧ replaceBlock v o 3 (tripleValues x y z) (o+1) =
      y ∧ replaceBlock v o 3 (tripleValues x y z) (o+2) = z := by
 refine ⟨replaceBlock_add v _ (o:=o) (i:=0) (by decide),?_,?_⟩ <;> erw [replaceBlock_add] <;> (first | rfl | decide)

abbrev tripleBlock (x y z : Y) := replaceBlock p.constBasepoint o 3 (tripleValues x y z)

def FillsTriple (x y z) := p.Fills (p.tripleBlock o x y z)

lemma update_middle {x y z : Y} (y' : Y) :
    Function.update (p.tripleBlock o x y z) (o+1) y' = p.tripleBlock o x y' z := by
 funext i; by_cases w : i=o+1; subst i; rw [Function.update_self]; exact (replace_triple_apply o x y' z p.constBasepoint).2.1.symm; by_cases f:InBlock o 3 i; swap; simp only [tripleBlock, Function.update_of_ne w,replaceBlock_outside f]; rw [Function.update_of_ne w]; obtain ⟨k,l⟩:=f; have u:i=o ∨ i=o+2:= by omega
 rcases u with t|t; subst i; exact (replace_triple_apply o x y z p.constBasepoint).1.trans (replace_triple_apply o x y' z p.constBasepoint).1.symm; subst i; exact (replace_triple_apply o x y z p.constBasepoint).2.2.trans (replace_triple_apply o x y' z p.constBasepoint).2.2.symm

lemma update_first {x y z : Y} (x' : Y) :
    Function.update (p.tripleBlock o x y z) o x' = p.tripleBlock o x' y z := by
 funext i; by_cases w:i=o; subst i; rw [Function.update_self]; exact (replace_triple_apply o x' y z p.constBasepoint).1.symm; rw [Function.update_of_ne w]; by_cases t:InBlock o 3 i; swap; simp only [tripleBlock,replaceBlock_outside t]; obtain ⟨a,b⟩:=t; have h:i=o+1∨ i=o+2:= by omega
 rcases h with z'|z'; subst i; exact (replace_triple_apply o x y z p.constBasepoint).2.1.trans (replace_triple_apply o x' y z p.constBasepoint).2.1.symm; subst i; exact (replace_triple_apply o x y z p.constBasepoint).2.2.trans (replace_triple_apply o x' y z p.constBasepoint).2.2.symm
include h
lemma exists_unique_middle (x z : Y) : ∃! y, FillsTriple p o x y z := by
 have l := p.uniqueFiller (p.tripleBlock o x p.basepoint z) (o+1) (by omega); simpa only [update_middle p o, FillsTriple] using l

def plus (x z : Y) : Y := (exists_unique_middle p o h x z).exists.choose

lemma fillsTriple_plus (x z : Y) : FillsTriple p o x (p.plus o h x z) z :=
  (exists_unique_middle p o h x z).exists.choose_spec

lemma fillsTriple_iff (x y z : Y) : FillsTriple p o x y z ↔ plus p o h x z = y :=
  ⟨fun l => (exists_unique_middle p o h x z).unique (fillsTriple_plus ..) l,
      fun t => t ▸ fillsTriple_plus ..⟩

lemma exists_left_neg (x : Y) : ∃ y, plus p o h y x = p.basepoint := by
 obtain ⟨y, l⟩ := (p.uniqueFiller (p.tripleBlock o p.basepoint p.basepoint x) o (by omega)).exists; rw [update_first p o] at l; exact ⟨y, (fillsTriple_iff p o h _ _ _).1 l⟩

lemma zero_plus (x : Y) : plus p o h p.basepoint x = x := by
 apply (fillsTriple_iff p o h p.basepoint x x).mp; apply (p.fills_congr _).1 (p.fills_adjacent (o+1) (by omega) x); intro i t; unfold tripleBlock replaceBlock tripleValues constBasepoint; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> omega

lemma plus_zero (x : Y) : plus p o h x p.basepoint = x := by
 apply (fillsTriple_iff p o h x x p.basepoint).1; apply (p.fills_congr _).1 (p.fills_adjacent o (by omega) x); intro i t; unfold tripleBlock replaceBlock tripleValues constBasepoint; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> omega

section

def tetrahedron (a b c d e f : Y) : ℕ→ℕ→ Y
| 0,1|1,0=>a
| 0,2|2,0=>b
| 0,3|3,0=>c
| 1,2|2,1=>d
| 1,3|3,1=>e
| 2,3|3,2=>f
| _,_=> p.basepoint

def FillsRow (v : ℕ→Y) (q : ℕ) (a b c d e f : Y) (j : ℕ) : Prop :=
  p.Fills (replaceBlock (if InBlock q 2 j then v else p.constBasepoint) o 3
      (if j = 0 then tripleValues a b c else if j = 1 then tripleValues a d e else if j =
        2 then tripleValues b d f else tripleValues c e f))

lemma fillsRow_of_others (v : ℕ→Y) (q : ℕ) (t : q < 3) (a b c d e f : Y) (i) (l : i ≤ 3)
    (w : ∀ j ≤ 3, i ≠ j→ FillsRow p o v q a b c d e f j) :
    FillsRow p o v q a b c d e f i := by
 let b':= tetrahedron p a b c d e f; have sym' {i j} (p : i≤3) (q : j≤3) : b' i j=b' j i:= by interval_cases i <;> interval_cases j <;> rfl
 have eqv (i) (t : i≤3): p.Fills (insideRow p b' v 3 q o i)↔ FillsRow p o v q a b c d e f i:= p.fills_block_congr _ _ _ (fun j h=> by interval_cases i <;> interval_cases j <;> rfl
 )
 exact (eqv i l).1 (p.fills_insideRow b' v 3 q o (fun i a j b => sym' a b) h t i l
     (fun j t k => (eqv j t).2 (w j t k)))

lemma plus_assoc (x y z : Y) : p.plus o h (p.plus o h x y) z = p.plus o h x (p.plus o h y z) := by
 let v := p.plus o h y z; let u := p.plus o h x y; let g := p.plus o h u z; have Q : FillsRow p o p.constBasepoint 0 x u y g v z 1 := by
   apply fillsRow_of_others p o h p.constBasepoint 0 (by decide) _ _ _ _ _ _ 1 (by decide); intro j t p'; interval_cases j <;> (try contradiction); exact fillsTriple_plus p o h x y; exact fillsTriple_plus p o h u z; exact fillsTriple_plus p o h y z
 exact ((fillsTriple_iff p o h x g v).1 Q).symm

end

abbrev addGroup : AddGroup Y where
 zero := p.basepoint
 add := p.plus o h
 zero_add := p.zero_plus o h
 add_zero := p.plus_zero o h
 add_assoc := plus_assoc p o h
 neg y := (exists_left_neg p o h y).choose
 neg_add_cancel y := (exists_left_neg p o h y).choose_spec
 nsmul := @nsmulRec Y ⟨p.basepoint⟩ ⟨p.plus o h⟩
 zsmul := @zsmulRec Y ⟨p.basepoint⟩ ⟨p.plus o h⟩ ⟨fun y => (p.exists_left_neg o h y).choose⟩ (@nsmulRec Y ⟨p.basepoint⟩ ⟨p.plus o h⟩)

end FillingRelation
end

end OAI.Topology.HomotopyGroup

/-! ## Addition from the filling relation -/

namespace OAI.Topology.HomotopyGroup

open Function Set
noncomputable section
variable {Y : Type} {k : ℕ}
namespace FillingRelation
variable (p : FillingRelation Y k)
section
variable (o : ℕ) (h : o+3 ≤ k)
local notation "F" => p.plus o h

lemma translate_triple_right (v : ℕ → Y) (a b c f : Y) :
    p.Fills (replaceBlock v o 3 (tripleValues a b c)) ↔ p.Fills (replaceBlock v o 3
        (tripleValues a (F b f) (F c f))) := by
 let q := p.FillsRow o v 0 a b c (F b f) (F c f) f; have b : q 2 := p.fillsTriple_plus o h b f; have c : q 3 := p.fillsTriple_plus o h c f
 change q 0 ↔ q 1; constructor
 · intro r; apply fillsRow_of_others p o h v 0 (by decide) _ _ _ _ _ _ 1 (by decide); intro j t p; interval_cases j <;> first | assumption | contradiction
 intro l; apply fillsRow_of_others p o h v 0 (by decide) _ _ _ _ _ _ 0 (by decide); intro j t p; interval_cases j <;> first | assumption | contradiction

lemma translate_triple_left (v : ℕ → Y) (a b c f : Y) :
    p.Fills (replaceBlock v o 3 (tripleValues a b c)) ↔ p.Fills (replaceBlock v o 3
        (tripleValues (F f a) (F f b) c)) := by
 let q := p.FillsRow o v 2 f (F f a) a (F f b) b c; have k : q 0 := p.fillsTriple_plus o h f a; have l : q 1 := p.fillsTriple_plus o h f b; change q 3 ↔ q 2; constructor
 · intro r; apply fillsRow_of_others p o h v 2 (by decide) _ _ _ _ _ _ 2 (by decide); intro j t p; interval_cases j <;> first | assumption| contradiction
 intro r; apply fillsRow_of_others p o h v 2 (by decide) _ _ _ _ _ _ 3 (by decide); intro j t p; interval_cases j <;> first| assumption| contradiction

def pairValues (x y : Y) (i : ℕ) : Y := if i = 0 then x else y

lemma replace_triple_left (v : ℕ→Y) (x y : Y) :
    replaceBlock v o 3 (tripleValues x y (v (o+2))) = replaceBlock v o 2 (pairValues x y) := by
 funext i; unfold replaceBlock tripleValues pairValues; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> first| omega|congr 1; omega

lemma replace_triple_right (v : ℕ→Y) (x y : Y) :
    replaceBlock v o 3 (tripleValues (v o) x y) = replaceBlock v (o+1) 2 (pairValues x y) := by
 funext i; unfold replaceBlock tripleValues pairValues; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> first | omega|congr 1; omega

lemma translate_pair_left (v : ℕ→ Y) (x y a : Y) :
    p.Fills (replaceBlock v o 2 (pairValues x y)) ↔ p.Fills (replaceBlock v o 2
        (pairValues (F a x) (F a y))) := by
  rw [← replace_triple_left, ← replace_triple_left]; exact p.translate_triple_left o h v _ _ _ a

lemma translate_pair_right (v : ℕ→ Y) (x y a : Y) :
    p.Fills (replaceBlock v (o+1) 2 (pairValues x y)) ↔ p.Fills (replaceBlock v (o+1) 2
        (pairValues (F x a) (F y a))) := by
  rw [← replace_triple_right o, ← replace_triple_right o]; exact p.translate_triple_right o h v _ _ _ _

lemma plus_eq_next_rev (k : o+1+3 ≤ k) (x y : Y) : F x y = p.plus (o+1) k y x := by

 let v := update p.constBasepoint o x; have a : x = x := rfl; let d := p.plus (o+1) k y x; have e (u z) : replaceBlock v o 3 (tripleValues (v o) u z) = p.tripleBlock o x u z := by
    rw [show v o=x from Function.update_self ..]; funext i; by_cases t : InBlock o 3 i; rw [tripleBlock,replaceBlock_inside t,replaceBlock_inside t]; rw [tripleBlock,replaceBlock_outside t,replaceBlock_outside t]; have h:i≠o:= by rintro rfl; apply t; exact ⟨le_rfl,by omega⟩
    exact Function.update_of_ne h ..
 apply (p.fillsTriple_iff o h x d y).1; unfold FillsTriple; rw [← e d y, replace_triple_right o]; let k' := p.translate_pair_left (o+1) k v x p.basepoint y; rw [p.plus_zero _ k] at k'; apply k'.1; rw [← replace_triple_right o, e]; exact (p.fillsTriple_iff o h _ _ _).2 (p.plus_zero o h x)

end
section
variable (h : 0+3 ≤ k) (v : 4 ≤ k)

local infixl:66 "◇₁" => p.plus 0 h

private def fourValues (x y z w : Y) (i : ℕ) :=
  if i = 0 then x else if i = 1 then y else if i = 2 then z else w

def fourBlock (x y z w : Y) := replaceBlock p.constBasepoint 0 4 (fourValues x y z w)
include h v
private lemma translate_last_pair (x y z w u : Y) :
    p.Fills (p.fourBlock x y z w) ↔ p.Fills (p.fourBlock x y (u◇₁ z) (u◇₁ w)) := by
 have a (z w : Y) : p.fourBlock x y z w= replaceBlock (p.fourBlock x y p.basepoint p.basepoint) (1+1) 2 (pairValues z w):= by funext i; by_cases v : i≤3; interval_cases i <;> rfl; rw [fourBlock,replaceBlock_outside (by unfold InBlock; omega),replaceBlock_outside (v:=p.fourBlock x y _ _) (by unfold InBlock; omega),fourBlock,replaceBlock_outside (by unfold InBlock; omega)]
 rw [p.plus_eq_next_rev 0 h v u z, p.plus_eq_next_rev 0 h v u w, a z w, a (p.plus 1 v z u) (p.plus 1 v w u)]; exact p.translate_pair_right 1 (by omega) _ _ _ u

lemma fills_four_iff (x y z w : Y) :
    letI := addGroup p 0 h
    p.Fills (p.fourBlock x y z w) ↔ y = x + -(w) + z := by
 let := addGroup p 0 h; rw [translate_last_pair p h v x y z w (-w)]; change p.Fills (p.fourBlock x y (-w+z) (-w+w)) ↔ _; rw [neg_add_cancel]
 rw [show fourBlock p x y (-w+z) 0 = p.tripleBlock 0 x y (-w+z) from by funext i; by_cases h : i ≤ 3; interval_cases i <;> rfl; rw [fourBlock, replaceBlock_outside (by unfold InBlock; omega), tripleBlock, replaceBlock_outside (by unfold InBlock; omega)]]
 change FillsTriple p 0 x y (-w+z) ↔ _; rw [p.fillsTriple_iff 0 h, add_assoc]; exact eq_comm

include h in
private def commutatorMatrix (d i : Y) : ℕ→ℕ→Y := by
 letI:= addGroup p 0 h; exact fun x y=> match x,y with
 | 0,2| 2,0=> -d
 | 0,4|4,0=> d
 | 1,4|4,1=> i+d
 | 2,4|4,2=> i
 | 1,2|2,1=> -d-i
 | _,_=>0

lemma plus_comm (x y : Y) : x ◇₁ y = y ◇₁ x := by
 let := p.addGroup 0 h; let F := commutatorMatrix p h x y; have Q {x y z w} {i : ℕ} (t : puncturedRow F i 0 = x) (u : puncturedRow F i 1 = y) (v' : puncturedRow F i 2 = z) (b : puncturedRow F i 3 = w) : p.Fills (replaceBlock p.constBasepoint 0 4 (puncturedRow F i)) ↔ y = x+-w+z := by
    apply Iff.trans (p.fills_block_congr p.constBasepoint _ (fourValues x y z w) (fun j k=> by interval_cases j <;> (first| exact t|exact u|exact v'|exact b))); exact p.fills_four_iff h v x y z w
 have t : p.Fills (replaceBlock p.constBasepoint 0 4 (puncturedRow F 4)) := by
   apply p.fills_zero_block F 4 0 _ v (by decide) 4 le_rfl; swap; intro i t j s; interval_cases i <;> interval_cases j <;> rfl
   intro i k h; interval_cases i; exact (Q (i := 0) (x := 0) rfl (y := -x) rfl (z := 0) rfl (w := x) rfl).2 (by simp); exact (Q (i := 1) (x := 0) rfl (y := -x-y) rfl (z := 0) rfl (w := y+x) rfl).2 (by simp [sub_eq_add_neg]); exact (Q (i := 2) (x := -x) rfl (y := -x-y) rfl (z := 0) rfl (w := y) rfl).2 (by simp [sub_eq_add_neg]); exact (Q (i := 3) (x := 0) rfl (y := 0) rfl (z := 0) rfl (w := 0) rfl).2 (by simp); contradiction
 have e := (Q (i := 4) (x := x) rfl (y := y+x) rfl (z := y) rfl (w := 0) rfl).1 t; rw [neg_zero, add_zero] at e; exact e.symm

end

abbrev addCommGroup (v : 4 ≤ k) : AddCommGroup Y where
 __ := addGroup p 0 (by omega)
 add_comm x y := plus_comm p _ v x y

end FillingRelation
end

end OAI.Topology.HomotopyGroup

namespace OAI.Topology.HomotopyGroup.FillingRelation

open Function Set Filter Finset
noncomputable section
variable {Y : Type} {k : ℕ} (p : FillingRelation Y k) (v : 4 ≤ k)
local notation "E" => addCommGroup p v
lemma plus_eq_add (a : ℕ) (w : a+3 ≤ k) (x y : Y) : letI := E; p.plus a w x y = x+y := by
 let := E; induction a generalizing x y with
 | zero=> rfl
 | succ n ih=> rw [← p.plus_eq_next_rev n (by omega) w y x, ih _ y x, add_comm]

lemma translate_adjacent (m) (w : m+2 ≤ k) (f : ℕ→Y) (x y s : Y) : letI :=
  E; p.Fills (replaceBlock f m 2 (pairValues x y)) ↔ p.Fills (replaceBlock f m 2
      (pairValues (s+x) (s+y))) := by
 let := E; by_cases h : m+3 ≤ k; rw [← plus_eq_add p v m h s x, ← plus_eq_add p v m h s y]; exact p.translate_pair_left m h f x y s
 obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega); exact (show p.Fills _ ↔ p.Fills (replaceBlock f _ _ (pairValues (x+s) (y+s))) by rw [← plus_eq_add p v m (by omega) x s, ← plus_eq_add p v m (by omega) y s]; exact p.translate_pair_right m _ f x y s) |>.trans (by rw [add_comm x s, add_comm y s])

include v

theorem alternating_sum_eq_zero (f : ℕ→Y) (q : p.Fills f) : letI :=
  E; ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • f i = 0 := by
 let := E; let F (f : ℕ →Y) := ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • f i; suffices u : ∀ i : ℕ, i < k→ ∃ g : ℕ→Y, (∀ j < i, g j = 0) ∧ p.Fills g ∧ F f = F g by
   obtain ⟨g, w, r, t⟩ := u (k-1) (by omega); have Q : g (k-1) = 0 := p.filler_unique (i := k-1) (by omega) r p.fills_const (fun x h e => w x (by omega)); change F f = _; rw [t]; apply Finset.sum_eq_zero; intro x h; rw [show g x = 0 from by rw [Finset.mem_range] at h; by_cases v : x < k-1; exact w _ v; rw [show x = k-1 by omega, Q], smul_zero]
 intro i h; induction i with
 | zero=> exact ⟨f, by simp,q,rfl⟩
 | succ i ih =>
   obtain ⟨g, w, q, e⟩ := ih (by omega); let z := -(g i); let f' := replaceBlock g i 2 (pairValues (z+g i) (z+g (i+1))); have A : f' i = 0 := (replaceBlock_add g _ (i := 0) (o := i) (by decide)).trans (neg_add_cancel (g i)); have B : f' (i+1) = z+g (i+1) := replaceBlock_add g _ (i := 1) (o := i) (by decide)
   have b : p.Fills f' := (translate_adjacent p v i (by omega) g _ _ _).1 (by apply (p.fills_congr _).1 q; intro j k; unfold replaceBlock pairValues; split_ifs <;> rename_i t <;> (try rfl) <;> (congr 1; unfold InBlock at *; omega))
   refine ⟨f', ?_, b, e.trans ?_⟩; intro j h; by_cases v : j = i; subst j; exact A; change replaceBlock .. = _ ; rw [replaceBlock_outside (by unfold InBlock; omega), w _ (by omega)]
   let G : Y := F g; let Z : ℕ → Y := fun k=> if k=i ∨ k=i+1 then z else 0; have c : f'= g + Z:= funext (fun x=> by change f' x = g x+ Z x; by_cases u:x=i; subst x; rw [show Z i=z from ite_eq_left (Or.inl rfl),A,add_neg_cancel]; by_cases r:x=i+1; subst x; rw [B,show Z (i+1)=z from ite_eq_left (.inr rfl),add_comm]; rw [show Z x=0 from ite_eq_right (fun h=> h.elim u r),add_zero]; exact replaceBlock_outside (by unfold InBlock; omega)); have M : F (g + Z)=F g+F Z:= by simp [F, Finset.sum_add_distrib,smul_add]
   rw [c, M]; symm; apply add_eq_left.mpr; unfold F; let d : Finset ℕ := {i, i+1}; rw [← Finset.sum_subset (s₁ := d)]; simp [d, Z, pow_succ]
   · intro j u; rw [Finset.mem_range]; simp [d] at u; omega
   · intro x l h; simp only [d, Finset.mem_insert, Finset.mem_singleton] at h; rw [show Z x = 0 from ite_eq_right h, smul_zero]

end

end OAI.Topology.HomotopyGroup.FillingRelation
