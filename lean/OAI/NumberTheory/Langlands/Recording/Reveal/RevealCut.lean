module

public import OAI.NumberTheory.Langlands.Recording.Reveal
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # On cuts: reveal one group; reveal all and sum back -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Reveal

open scoped Ac
open bipro

variable {C : Ac} {S T H : Type} [Finite S] [Finite T] [Finite H]
  (k : Reveal S H) (X : S → C)

lemma insert_select (j) : k.insert X j ≫ₐ k.select X j = aid _ := by
  rw [insert, select, Mor.seq_assoc]
  simp

lemma insert_select_ne {j j'} (h : j ≠ j') : k.insert X j ≫ₐ k.select X j' = 0 := by
  rw [insert, select, Mor.seq_assoc]
  simp [incl_proj_ne _ h]

lemma select_insert (j) : k.select X j ≫ₐ k.insert X j = k.mask X j := by
  refine ext_out fun s => ?_
  obtain ⟨a,ha⟩ : ∃ a, k.key s = a := ⟨_, rfl⟩
  lift s to k.fiber a using ha
  rw [mask, incl_map, ← k.incl_insert X a s, Mor.seq_assoc,
    ← Mor.seq_assoc (k.insert X a) (k.select X j)]
  by_cases h : a = j
  · subst j
    rw [insert_select, ite_eq_left s.prop, Mor.aid_seq, Mor.aid_seq]
  · rw [insert_select_ne _ _ h, ite_eq_right (fun h' => h (s.prop.symm.trans h')),
      Mor.zero_seq, Mor.zero_seq, Mor.seq_zero]

lemma mask_select (j) : k.mask X j ≫ₐ k.select X j = k.select X j := by
  rw [← select_insert, Mor.seq_assoc, insert_select, Mor.seq_aid]

variable [Abel C] {X}

lemma mask_eq_mask (j) (x y : El (bipro X)) :
    k.mask X j x = k.mask X j y ↔ k.select X j x = k.select X j y :=
  ⟨fun h => by rw [← k.mask_select X j, Mor.seq_apply, Mor.seq_apply, h],
    fun h => by rw [← k.select_insert X j, Mor.seq_apply, Mor.seq_apply, h]⟩

def readCut (U : Sb (bipro X)) (j) : Sb (k.groups X j) :=
  ((k.joinIso X).symm.sub U).head k.order j

def stepCut (U : Sb (bipro X)) : Sb (bipro X) :=
  (k.joinIso X).sub (Sb.prodPi (k.readCut U))

lemma mem_readCut {U : Sb (bipro X)} {j} {y} : y ∈ k.readCut U j ↔
    ∃ x ∈ U, (∀ i, k.order.lt j i → k.select X i x = 0) ∧ k.select X j x = y := by
  rw [readCut, Sb.mem_head]
  simp only [select, Mor.seq_apply]
  exact ⟨fun ⟨_,⟨x,hx,rfl⟩,h⟩ => ⟨x,hx,h⟩,
    fun ⟨x,hx,h⟩ => ⟨_,⟨x,hx,rfl⟩,h⟩⟩

lemma mem_stepCut {U : Sb (bipro X)} {x} : x ∈ k.stepCut U ↔
    ∀ j, ∃ y ∈ U, (∀ i, k.order.lt j i → k.mask X i y = 0) ∧ k.mask X j y = k.mask X j x := by
  have h (i) (y : El (bipro X)) : k.mask X i y = 0 ↔ k.select X i y = 0 := by
    simpa using k.mask_eq_mask i y 0
  simp only [stepCut, IsoA.mem_sub, Sb.mem_prodPi, mem_readCut, h, mask_eq_mask]
  simp only [select, Mor.seq_apply]

lemma readCut_lower {j} {U : Sb (bipro X)} {y} (h : k.insert X j y ∈ U) : y ∈ k.readCut U j := by
  let := k.order
  refine k.mem_readCut.mpr ⟨_,h, ?_, ?_⟩
  · intro i hi
    rw [← Mor.seq_apply, insert_select_ne _ _ (ne_of_lt hi)]
    simp
  · rw [← Mor.seq_apply, insert_select]
    simp

lemma readCut_upper {j} {U : Sb (bipro X)} {V : Sb (k.groups X j)}
    (h : (k.select X j).Sends U V) : k.readCut U j ≤ V := by
  intro y hy
  obtain ⟨_,hu,_,rfl⟩ := k.mem_readCut.mp hy
  exact h hu

lemma sends_insert {j} {U V : Sb (bipro X)} (h : (k.mask X j).Sends U V) :
    (k.insert X j).Sends (k.readCut U j) V := by
  intro y hy
  obtain ⟨_,hu,_,rfl⟩ := k.mem_readCut.mp hy
  rw [← Mor.seq_apply, select_insert]
  exact h hu

lemma sends_select {j} {U V : Sb (bipro X)} (h : (k.mask X j).Sends U V) :
    (k.select X j).Sends U (k.readCut V j) := by
  intro x hx
  apply k.readCut_lower
  rw [← Mor.seq_apply, select_insert]
  exact h hx

lemma sends_stepCut (l : Reveal T H) (ho : k.order = l.order)
    {Y : T → C} {f : Mor (bipro X) (bipro Y)}
    (h : ∀ j, k.mask X j ≫ₐ f = f ≫ₐ l.mask Y j)
    {U : Sb (bipro X)} {V : Sb (bipro Y)} (hf : f.Sends U V) :
    f.Sends (k.stepCut U) (l.stepCut V) := by
  intro x hx
  refine l.mem_stepCut.mpr fun j => ?_
  obtain ⟨y,hy,h₁,h₂⟩ := k.mem_stepCut.mp hx j
  rw [ho] at h₁
  refine ⟨_, hf hy, ?_, ?_⟩
  · intro i hi
    rw [← Mor.seq_apply, ← h, Mor.seq_apply, h₁ i hi]
    simp
  · simp only [← Mor.seq_apply, ← h]
    rw [Mor.seq_apply, Mor.seq_apply, h₂]

def pathCut (U : Sb (bipro X)) (w : List (Reveal S H)) : Sb (bipro X) :=
  w.foldr (fun k => k.stepCut) U

@[simp] lemma pathCut_nil (U : Sb (bipro X)) :
    pathCut U ([] : List (Reveal S H)) = U := rfl

@[simp] lemma pathCut_cons (U : Sb (bipro X)) (w : List (Reveal S H)) :
    pathCut U (k :: w) = k.stepCut (pathCut U w) := rfl

variable [Measured C] [LengthComplete C] (F : Score (Sb (bipro X)))

lemma ge_readCut (j) (t) : (k.read F j).ge t = k.readCut (F.ge t) j := by
  rw [read, Score.ge_head, IsoA.ge_score]
  rfl

lemma ge_stepCut (t) : (k.step F).ge t = k.stepCut (F.ge t) := by
  simp [step, IsoA.ge_score, stepCut, ge_readCut]

lemma ge_pathCut (w : List (Reveal S H)) (t) :
    (path F w).ge t = pathCut (F.ge t) w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => rw [path_cons, ge_stepCut, ih, pathCut_cons]

end OAI.NumberTheory.Langlands.Recording.Reveal
