module

public import OAI.NumberTheory.Langlands.LatticeModifications.BookMap
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Dust
import OAI.NumberTheory.Langlands.AcReassociation

/-! Book operations: monoidal functor, pointwise tensor. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Book

open scoped Ac

variable {α : Type} {M N : Ac.{0}} [Tensor M] [Tensor N]

section

variable (F : TFun M N)

def map (b : Book M α) : Book N α where
  v A := F (b.v A)
  unit := F.unit.hom ≫ₐ F.map b.unit
  mul A B C := (F.mul _ _).hom ≫ₐ F.map (b.mul A B C)

theorem arrow_mul {X X' Y Y' : M} (x : X = X') (y : Y = Y') :
    ArrowEq (F.mul X Y).hom (F.mul X' Y').hom := by
  cases x; cases y; exact .rfl

private theorem nat₁ {X X' : M} (f : Mor X X') (Y : M) :
    F.map f ▷ₐ F Y ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ F.map (f ▷ₐ Y) := by
  rw [← F.mul_nat, F.map_aid]

private theorem nat₂ (X : M) {Y Y' : M} (g : Mor Y Y') :
    F X ◁ₐ F.map g ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ F.map (X ◁ₐ g) := by
  rw [← F.mul_nat, F.map_aid]

variable [DecidableEq α] {b b' : Book M α} {A : Finset α}

theorem Valid.map (v : b.Valid A) : (b.map F).Valid A where
  unit_iso := F.unit.hom_isIso.seq (F.map_isIso v.unit_iso)
  assoc p q r t s := by
    simp only [Book.map, wr_seq, wl_seq, Mor.seq_assoc]
    rw [raₐ% nat₁, raₐ% nat₂, ← F.map_seq, v.assoc p q r t s, F.map_seq, raₐ% F.assoc,
      F.map_seq]
  braid p s := by
    simp only [Book.map]
    rw [v.braid p s, F.map_seq, raₐ% F.braid]
  lunit s := by
    simp only [Book.map, wr_seq, Mor.seq_assoc]
    rw [raₐ% nat₁, ← F.map_seq, v.lunit s, F.lunit]
  runit s := by
    simp only [Book.map, wl_seq, Mor.seq_assoc]
    rw [raₐ% nat₂, ← F.map_seq, v.runit s, F.runit]

theorem Agrees.map (h : Agrees A b b') : Agrees A (b.map F) (b'.map F) where
  obj s := congrArg F (h.obj s)
  unit := ArrowEq.seq .rfl (h.unit.map F.toAF)
  mul p s :=
    (arrow_mul F (h.obj (p.left.trans s)) (h.obj (p.right.trans s))).seq ((h.mul p s).map F.toAF)

theorem IsHom.map {f : ∀ B, Mor (b.v B) (b'.v B)} (h : IsHom A b b' f) :
    IsHom A (b.map F) (b'.map F) fun B => F.map (f B) where
  unit := by simp only [Book.map]; rw [Mor.seq_assoc, ← F.map_seq, h.unit]
  mul p s := by
    simp only [Book.map]; rw [Mor.seq_assoc, ← F.map_seq, h.mul p s, F.map_seq, raₐ% F.mul_nat]

end

def tensor (b c : Book M α) : Book M α where
  v A := b.v A ⊗ₒ c.v A
  unit := (tLUnit _).inv ≫ₐ b.unit ⊗ₐ c.unit
  mul A B C := (tInterchange ..).hom ≫ₐ b.mul A B C ⊗ₐ c.mul A B C

theorem arrow_interchange {W W' X X' Y Y' Z Z' : M}
    (w : W = W') (x : X = X') (y : Y = Y') (z : Z = Z') :
    ArrowEq (tInterchange W X Y Z).hom (tInterchange W' X' Y' Z').hom := by
  cases w; cases x; cases y; cases z; exact .rfl

variable [DecidableEq α] {b c b' c' : Book M α} {A : Finset α}

theorem Agrees.tensor (h : Agrees A b b') (k : Agrees A c c') :
    Agrees A (b.tensor c) (b'.tensor c') where
  obj s := by simp only [Book.tensor, h.obj s, k.obj s]
  unit := ArrowEq.seq .rfl (h.unit.tensor k.unit)
  mul p s :=
    let a := p.left.trans s
    let b := p.right.trans s
    (arrow_interchange (h.obj a) (k.obj a) (h.obj b) (k.obj b)).seq
      ((h.mul p s).tensor (k.mul p s))


open Dust

variable {β : Type} [DecidableEq β]

/-- Assignment copies, as in binary dust. -/
def copies (b : Book M α) (g : Finset α → Finset β) : Book M α where
  v D := bipro fun _ : Bits (g D) => b.v D
  unit := bipro.lift fun _ => b.unit
  mul A B C := bipro.lift fun s =>
    bipro.proj _ (s.res _) ⊗ₐ bipro.proj _ (s.res _) ≫ₐ b.mul A B C

def cutBits (t E : Finset β) : Bits E :=
  ⟨t ∩ E, Finset.mem_powerset.mpr Finset.inter_subset_right⟩

theorem cutBits_res {E D : Finset β} (t : Finset β) (h : D ⊆ E) :
    (cutBits t E).res D = cutBits t D :=
  Subtype.ext <| show t ∩ E ∩ D = t ∩ D by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr h]

variable (g : Finset α → Finset β)

theorem cutBits_isHom (b : Book M α) (hg : Monotone g) (t : Finset β) :
    IsHom A (b.copies g) b (fun D => bipro.proj _ (cutBits t (g D))) where
  unit := bipro.lift_proj ..
  mul p _ := by
    simp only [copies, bipro.lift_proj, cutBits_res t (hg p.left), cutBits_res t (hg p.right)]

theorem Valid.copies (v : b.Valid A) (hg : Monotone g) (e : g ∅ = ∅) :
    (b.copies g).Valid A := by
  refine valid_of_joint _ (cutBits_isHom g b hg) v ?_ ?_
  · intro _ _ _ x y h
    refine bipro.ext_in fun s => ?_
    have E : cutBits s.val _ = s := Subtype.ext (Finset.inter_eq_left.mpr s.sub)
    rw [← E]
    exact h s.val
  · apply Mor.IsIso.of_seq_left (g := bipro.proj _ (cutBits ∅ _))
    · simp only [Book.copies, bipro.lift_proj]
      exact v.unit_iso
    · refine ⟨bipro.lift (fun _ => aid _), bipro.ext_in fun s => ?_, by simp⟩
      have E : cutBits ∅ _ = s := Subtype.ext <|
        (Finset.empty_inter _).trans (Finset.subset_empty.mp (s.sub.trans (le_of_eq e))).symm
      simp [E]

theorem IsHom.copies {f : ∀ D, Mor (b.v D) (b'.v D)} (h : IsHom A b b' f) :
    IsHom A (b.copies g) (b'.copies g) fun D => bipro.map (fun _ => f D) where
  unit := bipro.ext_in fun i => by simp [Book.copies, h.unit]
  mul p s := bipro.ext_in fun i => by
    simp only [Book.copies, Mor.seq_assoc, bipro.map_proj, bipro.lift_proj, bipro.lift_proj_seq]
    rw [h.mul p s, ← raₐ% tMap_seq, ← raₐ% tMap_seq,
      bipro.map_proj, bipro.map_proj]

omit [DecidableEq β] in
private theorem copies_unit_congr {X X' : M} {u u' : Finset β}
    {f : Mor (tUnit M) X} {f' : Mor (tUnit M) X'} (h : ArrowEq f f') (e : u = u') :
    ArrowEq (bipro.lift (fun _ : Bits u => f)) (bipro.lift (fun _ : Bits u' => f')) := by
  have k := h.tgt
  cases k; cases e; cases h.eq; exact .rfl

private theorem copies_mul_congr {X Y Z X' Y' Z' : M} {s t u s' t' u' : Finset β}
    {f : Mor (X ⊗ₒ Y) Z} {f' : Mor (X' ⊗ₒ Y') Z'}
    (x : X = X') (y : Y = Y') (h : ArrowEq f f')
    (a : s = s') (b : t = t') (c : u = u') :
    ArrowEq
      (bipro.lift (fun i : Bits u =>
        bipro.proj (fun _ => X) (i.res s) ⊗ₐ bipro.proj (fun _ => Y) (i.res t) ≫ₐ f))
      (bipro.lift (fun i : Bits u' =>
        bipro.proj (fun _ => X') (i.res s') ⊗ₐ bipro.proj (fun _ => Y') (i.res t') ≫ₐ f')) := by
  cases x; cases y; cases h.tgt; cases a; cases b; cases c; cases h.eq; exact .rfl

variable {g}

theorem Agrees.copies {g' : Finset α → Finset β}
    (h : Agrees A b b') (eq : ∀ D, D ⊆ A → g D = g' D) :
    Agrees A (b.copies g) (b'.copies g') where
  obj s := congrArg₂ (fun g x => bipro fun _ : Bits g => x) (eq _ s) (h.obj s)
  unit := copies_unit_congr h.unit (eq ∅ (Finset.empty_subset _))
  mul p s :=
    let a := p.left.trans s
    let b := p.right.trans s
    copies_mul_congr (h.obj a) (h.obj b) (h.mul p s) (eq _ a) (eq _ b) (eq _ s)

end OAI.NumberTheory.Langlands.LatticeModifications.Book
