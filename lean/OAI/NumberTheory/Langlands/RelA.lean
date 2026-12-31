module

public import OAI.NumberTheory.Langlands.AbelSb

/-!
# Linear relations

In an abelian category with chasing coordinates, a relation from X to Y is a
subobject of their biproduct. For definitional behavior (e.g. composite really
means ∃ over middle elements), we store its two-argument predicate. This file
defines core algebraic operations. See `Defect` and `Layout` for applications
to defect calculus (finite-stage control, no length quotient required).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
variable {C : Ac} [Abel C] {X Y Z W : C}

/-- Linear relation, equivalently subobject of a biproduct. -/
structure RelA (X Y : C) where
  rel : El X → El Y → Prop
  valid : IsSb (fun p : El (bip X Y) => rel (bip.fst.act p) (bip.snd.act p))

instance : CoeFun (RelA X Y) (fun _ => El X → El Y → Prop) := ⟨RelA.rel⟩

namespace RelA

variable {R R' : RelA X Y} {x : El X} {y : El Y}

@[ext] theorem ext (h : ∀ x y, R x y ↔ R' x y) : R = R' := by
  cases R; cases R'
  congr
  exact funext fun x => funext fun y => propext (h x y)

instance : PartialOrder (RelA X Y) where
  le R R' := ∀ ⦃x y⦄, R x y → R' x y
  le_refl _ _ _ := id
  le_trans _ _ _ h h' _ _ a := h' (h a)
  le_antisymm _ _ h h' := ext fun _ _ => ⟨fun hr => h hr, fun hr => h' hr⟩

/-- The graph as a subobject. -/
def sb (R : RelA X Y) : Sb (bip X Y) := ⟨_, R.valid⟩

@[simp] theorem mem_sb {p} : p ∈ R.sb ↔ R (bip.fst.act p) (bip.snd.act p) := .rfl

theorem pair_mem_sb : bip.pair x y ∈ R.sb ↔ R x y := by simp

/-- Make a relation from a subobject. -/
def ofSb (S : Sb (bip X Y)) : RelA X Y :=
  ⟨fun x y => bip.pair x y ∈ S, by simp only [bip.pair_eta]; exact S.isSb⟩

@[simp] theorem ofSb_rel (S : Sb (bip X Y)) :
    (ofSb S) x y ↔ bip.pair x y ∈ S := .rfl

@[simp] theorem sb_ofSb (S : Sb (bip X Y)) : (ofSb S).sb = S := by ext; simp

@[simp] theorem ofSb_sb (R : RelA X Y) : ofSb R.sb = R := ext fun _ _ => pair_mem_sb

@[simp] theorem sb_le : R.sb ≤ R'.sb ↔ R ≤ R' :=
  ⟨fun h _ _ hr => pair_mem_sb.mp (h (pair_mem_sb.mpr hr)), fun h _ hr => h hr⟩

/-- Graph relation of a morphism. -/
def _root_.OAI.NumberTheory.Langlands.Mor.asRel (f : Mor X Y) : RelA X Y :=
  ⟨fun x y => f x = y, f.isSb_graph⟩

@[simp] theorem asRel_rel (f : Mor X Y) : f.asRel x y ↔ f x = y := .rfl

@[simp] theorem sb_asRel (f : Mor X Y) : f.asRel.sb = f.graph := rfl

/-- Identity relation. -/
def refl (X : C) : RelA X X :=
  ⟨Eq, by simpa using (aid X).isSb_graph⟩


@[simp] theorem refl_rel (x x' : El X) : refl X x x' ↔ x = x' := .rfl

@[simp] theorem aid_asRel (X : C) : (aid X).asRel = refl X := by ext; simp

/-- Pull two morphisms against a relation to give a single subobject. -/
def restrict (R : RelA X Y) (f : Mor Z X) (g : Mor Z Y) : Sb Z :=
  ⟨fun z => R (f z) (g z), ((bip.lift f g).isSb_pull R.sb).congr (by simp)⟩

@[simp] theorem mem_restrict {f : Mor Z X} {g : Mor Z Y} {z} :
    z ∈ R.restrict f g ↔ R (f z) (g z) := .rfl

/-- Reverse relation. -/
def flip (R : RelA X Y) : RelA Y X :=
  ⟨fun y x => R x y, (R.restrict bip.snd bip.fst).isSb⟩

@[simp] theorem flip_rel : R.flip y x ↔ R x y := .rfl

@[simp] theorem flip_flip (R : RelA X Y) : R.flip.flip = R := rfl

@[simp] theorem flip_refl (X : C) : (refl X).flip = refl X := ext fun _ _ => eq_comm

@[simp] theorem flip_le_flip : R.flip ≤ R'.flip ↔ R ≤ R' :=
  ⟨fun h _ _ hr => h hr, fun h _ _ hr => h hr⟩

theorem isSb_exists (P : El X → El Y → Prop)
    (h : IsSb (fun p : El (bip X Y) => P (bip.fst.act p) (bip.snd.act p))) :
    IsSb (fun x => ∃ y, P x y) := by
  refine (bip.fst.isSb_push ⟨_, h⟩).congr fun x => ?_
  change (∃ p : El (bip X Y), P (bip.fst.act p) (bip.snd.act p) ∧ bip.fst.act p = x) ↔ _
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, hp⟩
  · rintro ⟨y, hy⟩; exact ⟨bip.pair x y, by simpa, by simp⟩

/-- Diagrammatic composition by ordinary relational composition. -/
def seq (R : RelA X Y) (S : RelA Y Z) : RelA X Z :=
  ⟨fun x z => ∃ y, R x y ∧ S y z, by
    apply isSb_exists
    exact ((R.restrict (bip.fst ≫ₐ bip.fst) bip.snd).isSb_inf
      (S.restrict bip.snd (bip.fst ≫ₐ bip.snd))).congr (by simp)⟩

end RelA

namespace Ac

scoped infixr:80 " ≫ᵣ " => RelA.seq

end Ac

namespace RelA

theorem seq_rel {R : RelA X Y} {S : RelA Y Z} {x z} :
    (R ≫ᵣ S) x z ↔ ∃ y, R x y ∧ S y z := .rfl

@[simp] theorem refl_seq (R : RelA X Y) : refl X ≫ᵣ R = R := by ext; simp [seq_rel]
@[simp] theorem seq_refl (R : RelA X Y) : R ≫ᵣ refl Y = R := by ext; simp [seq_rel]

@[simp] theorem seq_assoc (R : RelA X Y) (S : RelA Y Z) (T : RelA Z W) :
    (R ≫ᵣ S) ≫ᵣ T = R ≫ᵣ S ≫ᵣ T := by
  ext
  exact ⟨fun ⟨z, ⟨y, hr, hs⟩, ht⟩ => ⟨y, hr, z, hs, ht⟩,
    fun ⟨y, hr, z, hs, ht⟩ => ⟨z, ⟨y, hr, hs⟩, ht⟩⟩

@[simp] theorem flip_seq (R : RelA X Y) (S : RelA Y Z) :
    (R ≫ᵣ S).flip = S.flip ≫ᵣ R.flip := ext fun _ _ => exists_congr fun _ => and_comm

theorem seq_asRel (f : Mor X Y) (g : Mor Y Z) :
    (f ≫ₐ g).asRel = f.asRel ≫ᵣ g.asRel := by ext; simp [seq_rel]

/-- Forward propagation of a subobject. -/
def push (R : RelA X Y) (A : Sb X) : Sb Y :=
  ⟨fun y => ∃ x ∈ A, R x y, isSb_exists (fun y x => x ∈ A ∧ R x y)
    ((bip.snd.pull A).isSb_inf R.flip.sb)⟩

/-- Backward propagation of a subobject via the reversed relation. -/
def pull (R : RelA X Y) (B : Sb Y) : Sb X := R.flip.push B

/-- Range. -/
def range (R : RelA X Y) : Sb Y :=
  ⟨_, isSb_exists R.flip R.flip.valid⟩

/-- Domain. -/
def dom (R : RelA X Y) : Sb X :=
  ⟨_, isSb_exists R R.valid⟩

/-- Kernel. -/
def ker (R : RelA X Y) : Sb X :=
  ⟨fun x => R x 0, (R.restrict (aid _) 0).isSb.congr fun x => by
    change R ((aid X) x) ((0 : Mor X Y) x) ↔ _
    simp⟩

/-- Multiple values at zero (kernel of the reverse relation). -/
def mulVal (R : RelA X Y) : Sb Y := R.flip.ker

variable {R : RelA X Y} {x : El X} {y : El Y}

theorem mem_push {A : Sb X} : y ∈ R.push A ↔ ∃ x ∈ A, R x y := .rfl
theorem mem_pull {B : Sb Y} : x ∈ R.pull B ↔ ∃ y ∈ B, R x y := .rfl
theorem mem_range : y ∈ R.range ↔ ∃ x, R x y := .rfl
theorem mem_dom : x ∈ R.dom ↔ ∃ y, R x y := .rfl
theorem mem_ker : x ∈ R.ker ↔ R x 0 := .rfl
theorem mem_mulVal : y ∈ R.mulVal ↔ R 0 y := .rfl

end RelA
end OAI.NumberTheory.Langlands

