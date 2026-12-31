module

public import OAI.NumberTheory.Langlands.GradeTensor
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Box and lex cells

We use two models of a product cell: lexicographic composition,
and boxes obtained by tensoring spans. Boxes will exhibit
permutation symmetry more easily. (See `Cell`.)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands

open scoped Ac
variable {C : Ac} [Abel C] {X Y Z W : C}

/-- A span. -/
structure Tab (X Y : C) where
  T : C
  f : Mor T X
  g : Mor T Y

namespace Tab

variable (s : Tab X Y)

def rel : RelA X Y := s.f.asRel.flip ≫ᵣ s.g.asRel

lemma holds (x y) : s.rel x y ↔ ∃ m, s.f m = x ∧ s.g m = y := Iff.rfl

lemma ev (m) : s.rel (s.f m) (s.g m) := ⟨_, rfl, rfl⟩

lemma dom : s.rel.dom = s.f.range := by simp [rel, RelA.dom_seq]
lemma range : s.rel.range = s.g.range := by simp [rel, RelA.range_seq]
lemma ker : s.rel.ker = s.f.push s.g.ker := by simp [rel, RelA.ker_seq, RelA.pull]

def of (R : RelA X Y) : Tab X Y :=
  ⟨R.sb.obj, R.sb.incl ≫ₐ bip.fst, R.sb.incl ≫ₐ bip.snd⟩

@[simp] lemma rel_of (R : RelA X Y) : (of R).rel = R := by
  ext x y
  simp only [holds, of, Mor.seq_apply]
  constructor
  · rintro ⟨m,rfl,rfl⟩
    exact R.sb.incl_mem m
  intro h
  have : bip.pair x y ∈ R.sb.incl.range := by simpa
  obtain ⟨m,hm⟩ := this
  exact ⟨m,by simp [hm],by simp [hm]⟩

variable [SemTensor C]

def tensor (t : Tab Z W) : Tab (X ⊗ₒ Z) (Y ⊗ₒ W) :=
  ⟨s.T ⊗ₒ t.T, s.f ⊗ₐ t.f, s.g ⊗ₐ t.g⟩

end Tab

variable [SemTensor C]

def lexCell (R : RelA X Y) (S : RelA Z W) : RelA (X ⊗ₒ Z) (Y ⊗ₒ W) :=
  (tRight Z).relMap R ≫ᵣ (tLeft Y).relMap S

variable [TensorExact C]

namespace lexCell

variable (R : RelA X Y) (S : RelA Z W)

-- dom, ker, push as in ../../GradeTensor.lean
lemma dom :
    (lexCell R S).dom = R.dom.tensor S.dom ⊔ R.ker.tensor ⊤ := by
  rw [lexCell, RelA.dom_seq, ← (tLeft_exact Y).sub_rel_dom,
    ← Sb.top_tensor, RelA.pull, ← AF.relMap_flip, RelA.push_right_tensor]
  simp

lemma ker :
    (lexCell R S).ker = R.dom.tensor S.ker ⊔ R.ker.tensor ⊤ := by
  rw [lexCell, RelA.ker_seq, ← (tLeft_exact Y).sub_rel_ker,
    ← Sb.top_tensor, RelA.pull, ← AF.relMap_flip, RelA.push_right_tensor]
  simp

variable {R S}

lemma push (r : R.mulVal = ⊥) (s : S.mulVal = ⊥) (A : Sb X) (C : Sb Z) :
    (lexCell R S).push (A.tensor C) = (R.push A).tensor (S.push C) := by
  rw [lexCell, RelA.seq_push, RelA.push_right_tensor, r, Sb.bot_tensor, sup_bot_eq,
    RelA.push_left_tensor, s, Sb.tensor_bot, sup_bot_eq]

lemma mulVal (r : R.mulVal = ⊥) (s : S.mulVal = ⊥) :
    (lexCell R S).mulVal = ⊥ := by simpa [r,s] using push r s ⊥ ⊥

lemma range (r : R.mulVal = ⊥) (s : S.mulVal = ⊥) :
    (lexCell R S).range = R.range.tensor S.range := by simpa using push r s ⊤ ⊤

lemma pull (r : R.mulVal = ⊥) (s : S.mulVal = ⊥)
    {B : Sb Y} {D : Sb W} (hb : B ≤ R.range) (hd : D ≤ S.range) :
    (lexCell R S).pull (B.tensor D) =
      (R.pull B).tensor (S.pull D) ⊔ (lexCell R S).ker := by
  have le : (R.pull B).tensor (S.pull D) ≤ (lexCell R S).dom := by
    rw [dom]
    exact le_sup_of_le_left <| Sb.tensor_mono
      (R.flip.push_le_range _) (S.flip.push_le_range _)
  simpa only [push r s, RelA.push_pull, r,s, inf_eq_left.mpr hb,
    inf_eq_left.mpr hd, sup_bot_eq, inf_eq_left.mpr le] using
    (lexCell R S).pull_push ((R.pull B).tensor (S.pull D))

omit [TensorExact C] in
lemma mono {R' : RelA X Y} {S' : RelA Z W}
    (r : R ≤ R') (s : S ≤ S') : lexCell R S ≤ lexCell R' S' :=
  fun _ _ ⟨y,h,k⟩ => ⟨y,(tRight Z).relMap_mono r h,(tLeft Y).relMap_mono s k⟩

omit [TensorExact C] in
lemma asRel (f : Mor X Y) (g : Mor Z W) :
    lexCell f.asRel g.asRel = (f ⊗ₐ g).asRel := by
  rw [lexCell, AF.relMap_asRel, AF.relMap_asRel, ← RelA.seq_asRel]
  exact congrArg Mor.asRel (wr_seq_wl ..)

end lexCell

lemma kerTensor (f : Mor X Y) (g : Mor Z W) :
    (f ⊗ₐ g).ker = (⊤ : Sb X).tensor g.ker ⊔ f.ker.tensor ⊤ := by
  simpa [lexCell.asRel] using lexCell.ker f.asRel g.asRel

namespace Tab

variable (s : Tab X Y) (t : Tab Z W)

lemma tensor_dom :
    (s.tensor t).rel.dom = s.rel.dom.tensor t.rel.dom := by
  rw [dom,dom,dom]; exact Mor.range_tensor ..

lemma tensor_range :
    (s.tensor t).rel.range = s.rel.range.tensor t.rel.range := by
  rw [range,range,range]; exact Mor.range_tensor ..

lemma tensor_ker :
    (s.tensor t).rel.ker =
      s.rel.ker.tensor t.rel.dom ⊔ s.rel.dom.tensor t.rel.ker := by
  simp only [ker, dom, tensor, kerTensor, Mor.push_sup, Sb.push_tensor, Mor.push_top]
  exact sup_comm ..

lemma tensor_le :
    (s.tensor t).rel ≤ lexCell s.rel t.rel := by
  rintro _ _ ⟨m,rfl,rfl⟩
  simp only [tensor,lexCell,rel,(tRight_exact _).relMap_seq,(tLeft_exact _).relMap_seq,
    AF.relMap_flip,AF.relMap_asRel,RelA.seq_rel, RelA.flip_rel, RelA.asRel_rel]
  refine ⟨(s.g ⊗ₐ t.f) m, ⟨(_ ◁ₐ t.f) m, ?_, ?_⟩, (s.g ▷ₐ _) m, ?_, ?_⟩
  all_goals
    erw [← Mor.seq_apply]
    exact congrArg (fun f => Mor.act f m) (by first | exact wl_seq_wr .. | exact wr_seq_wl ..)

end Tab
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
