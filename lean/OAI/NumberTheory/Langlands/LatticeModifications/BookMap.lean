module

public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook
public import Mathlib.Data.Finset.Image
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Book morphisms and basic combinators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace ArrowEq

variable {N : Ac} {X Y Z X' Y' Z' : N}

theorem isIso {f : Mor X Y} {f' : Mor X' Y'} (h : ArrowEq f f')
    (h' : f'.IsIso) : f.IsIso := by
  cases h; exact h'

theorem aid (a : X = X') : ArrowEq (aid X) (aid X') := by cases a; exact .rfl

theorem transfer {f g : Mor X Y} {f' g' : Mor X' Y'}
    (h : ArrowEq f f') (k : ArrowEq g g') (e : f' = g') :
    f = g := (h.trans ((ArrowEq.ofEq e).trans k.symm)).eq

variable [Tensor N]

theorem assoc (a : X = X') (b : Y = Y') (c : Z = Z') :
    ArrowEq (tAssoc X Y Z).hom (tAssoc X' Y' Z').hom := by
  cases a; cases b; cases c; exact .rfl

theorem braid (a : X = X') (b : Y = Y') :
    ArrowEq (tBraid X Y).hom (tBraid X' Y').hom := by
  cases a; cases b; exact .rfl

theorem lunit (a : X = X') : ArrowEq (tLUnit X).hom (tLUnit X').hom := by
  cases a; exact .rfl

theorem runit (a : X = X') : ArrowEq (tRUnit X).hom (tRUnit X').hom := by
  cases a; exact .rfl

end ArrowEq

variable {α β : Type} {N : Ac.{0}} [Tensor N]

namespace Book

section

variable [DecidableEq α]

/-- Book homomorphism on a dictionary. -/
structure IsHom (F : Finset α) (b b' : Book N α)
    (f : ∀ A, Mor (b.v A) (b'.v A)) : Prop where
  unit : b.unit ≫ₐ f _ = b'.unit
  mul {A B C} : CatWords A B C → C ⊆ F →
    b.mul A B C ≫ₐ f C = f A ⊗ₐ f B ≫ₐ b'.mul A B C

variable {b b' b'' : Book N α} {F F' : Finset α} {f : ∀ A, Mor (b.v A) (b'.v A)}

theorem Valid.mono (h : b.Valid F') (s : F ⊆ F') : b.Valid F :=
  ⟨h.unit_iso, fun p q r t a => h.assoc p q r t (a.trans s),
    fun p a => h.braid p (a.trans s),
    fun a => h.lunit (a.trans s), fun a => h.runit (a.trans s)⟩

theorem IsHom.refl (F) (b : Book N α) : IsHom F b b fun _ => aid _ :=
  ⟨Mor.seq_aid _, fun _ _ => by simp⟩

theorem IsHom.mono (h : IsHom F' b b' f) (s : F ⊆ F') : IsHom F b b' f :=
  ⟨h.unit, fun p a => h.mul p (a.trans s)⟩

theorem IsHom.seq (h : IsHom F b b' f)
    {g : ∀ A, Mor (b'.v A) (b''.v A)} (k : IsHom F b' b'' g) :
    IsHom F b b'' fun A => f A ≫ₐ g A :=
  ⟨by rw [← Mor.seq_assoc, h.unit, k.unit],
   fun p s => by rw [raₐ% h.mul p s, k.mul p s, tMap_seq, Mor.seq_assoc]⟩

private theorem fork₁ {A B C D E : N} (x : Mor A B) (y : Mor B C) (z : Mor D E) :
    (x ≫ₐ y) ⊗ₐ z = x ⊗ₐ z ≫ₐ y ▷ₐ E := by rw [← tMap_seq, Mor.seq_aid]

private theorem fork₂ {A B C D E : N} (x : Mor A B) (y : Mor B C) (z : Mor D E) :
    z ⊗ₐ (x ≫ₐ y) = z ⊗ₐ x ≫ₐ E ◁ₐ y := by rw [← tMap_seq, Mor.seq_aid]

theorem valid_of_joint {ι : Type*} (f : ∀ _i : ι, ∀ A, Mor (b.v A) (b'.v A))
    (h : ∀ i, IsHom F b b' (f i)) (h' : b'.Valid F)
    (mono : ∀ {A}, A ⊆ F → ∀ {Z} {x y : Mor Z (b.v A)},
      (∀ i, x ≫ₐ f i A = y ≫ₐ f i A) → x = y)
    (u : b.unit.IsIso) :
    b.Valid F where
  unit_iso := u
  assoc p q r t s := by
    apply mono s
    intro i
    simp only [Mor.seq_assoc]
    rw [(h i).mul q s, (h i).mul t s, ← raₐ% tMap_seq,
      (h i).mul p (q.left.trans s), ← raₐ% tMap_seq (aid _),
      (h i).mul r (t.right.trans s), Mor.aid_seq]
    -- fork multiplication maps
    rw [fork₁, fork₂, Mor.seq_assoc, h'.assoc p q r t s, raₐ% tAssoc_nat,
      Mor.seq_assoc]
  braid p s := mono s (fun i => by
    rw [Mor.seq_assoc, (h i).mul p s, (h i).mul p.symm s, h'.braid p s, raₐ% tBraid_nat])
  lunit {A} s := mono s (fun i => by
    have p : CatWords ∅ A A := ⟨by simp, by simp⟩
    rw [Mor.seq_assoc, (h i).mul p s, ← raₐ% tMap_seq, (h i).unit, Mor.aid_seq,
      ← wl_seq_wr, Mor.seq_assoc, h'.lunit s, tLUnit_nat])
  runit {A} s := mono s (fun i => by
    have p : CatWords A ∅ A := ⟨by simp, by simp⟩
    rw [Mor.seq_assoc, (h i).mul p s, ← raₐ% tMap_seq, (h i).unit, Mor.aid_seq,
      ← wr_seq_wl, Mor.seq_assoc, h'.runit s, tRUnit_nat])

/-- Inherit validity for a subbook. -/
theorem IsHom.valid (h : IsHom F b b' f) (h' : b'.Valid F)
    (mono : ∀ {A}, A ⊆ F → ∀ {Z} {x y : Mor Z (b.v A)},
      x ≫ₐ f A = y ≫ₐ f A → x = y) :
    b.Valid F :=
  valid_of_joint (fun _ : Unit => f) (fun _ => h) h' (fun s _ _ _ e => mono s (e ())) (by
    have hf : (f ∅).IsIso := by
      let g := h'.unit_iso.iso.inv ≫ₐ b.unit
      have gf : g ≫ₐ f ∅ = aid _ := by
        unfold g; rw [ Mor.seq_assoc, h.unit]
        exact h'.unit_iso.iso.inv_hom
      exact ⟨g, mono (Finset.empty_subset _) (by simp [gf]), gf⟩
    exact Mor.IsIso.of_seq_left (by rw [h.unit]; exact h'.unit_iso) hf)

namespace Agrees

theorem refl (F) (b : Book N α) : Agrees F b b := ⟨fun _ => rfl, .rfl, fun _ _ => .rfl⟩

theorem symm (h : Agrees F b b') : Agrees F b' b :=
  ⟨fun s => (h.obj s).symm, h.unit.symm, fun p s => (h.mul p s).symm⟩

theorem trans (h : Agrees F b b') (k : Agrees F b' b'') : Agrees F b b'' :=
  ⟨fun s => (h.obj s).trans (k.obj s), h.unit.trans k.unit,
    fun p s => (h.mul p s).trans (k.mul p s)⟩

theorem mono (h : Agrees F' b b') (s : F ⊆ F') : Agrees F b b' :=
  ⟨fun t => h.obj (t.trans s), h.unit, fun p t => h.mul p (t.trans s)⟩

theorem valid (h : Agrees F b b') (k : b'.Valid F) : b.Valid F where
  unit_iso := h.unit.isIso k.unit_iso
  assoc p q r t s :=
    let a := h.obj (t.left.trans s)
    let b := h.obj (r.left.trans (t.right.trans s))
    let c := h.obj (q.right.trans s)
    let lhs := ((h.mul p (q.left.trans s)).wr c).seq (h.mul q s)
    let rhs := (ArrowEq.assoc a b c).seq
      (((h.mul r (t.right.trans s)).wl a).seq (h.mul t s))
    lhs.transfer rhs (k.assoc p q r t s)
  braid p s :=
    (h.mul p s).transfer
      ((ArrowEq.braid (h.obj (p.left.trans s)) (h.obj (p.right.trans s))).seq (h.mul p.symm s))
      (k.braid p s)
  lunit s := ((h.unit.wr (h.obj s)).seq (h.mul ⟨by simp, by simp⟩ s)).transfer
    (ArrowEq.lunit (h.obj s)) (k.lunit s)
  runit s := ((h.unit.wl (h.obj s)).seq (h.mul ⟨by simp, by simp⟩ s)).transfer
    (ArrowEq.runit (h.obj s)) (k.runit s)

end Agrees

end

/-- Pull back via a map on words. -/
def pull (b : Book N α) (u : Finset β → Finset α) (h : u ∅ = ∅) : Book N β where
  v A := b.v (u A)
  unit := castArrow rfl (congrArg b.v h.symm) b.unit
  mul A B C := b.mul (u A) (u B) (u C)

theorem pull_unit (b : Book N α) (u : Finset β → Finset α) (h : u ∅ = ∅) :
    ArrowEq (b.pull u h).unit b.unit :=
  castArrow_arrowEq rfl (congrArg b.v h.symm) b.unit

section

variable [DecidableEq α] [DecidableEq β]

structure Takes (G : Finset β) (F : Finset α) (u : Finset β → Finset α) : Prop where
  sub {A} : A ⊆ G → u A ⊆ F
  cat {A B C} : CatWords A B C → C ⊆ G → CatWords (u A) (u B) (u C)

variable {F : Finset α} {G : Finset β} {u u' : Finset β → Finset α}
  {b b' : Book N α}

theorem Takes.empty (t : Takes G F u) : u ∅ = ∅ :=
  disjoint_self.mp (t.cat (A := ∅) (B := ∅) ⟨by simp, by simp⟩ (Finset.empty_subset _)).disj

omit [DecidableEq α] in
theorem mul_congr (b : Book N α) {A B C A' B' C'} (a : A = A') (b' : B = B') (c : C = C') :
    ArrowEq (b.mul A B C) (b.mul A' B' C') := by
  cases a; cases b'; cases c; exact .rfl

theorem Valid.pull (v : b.Valid F) (t : Takes G F u) :
    (b.pull u t.empty).Valid G where
  unit_iso := (pull_unit ..).isIso v.unit_iso
  assoc p q r s a := v.assoc (t.cat p (q.left.trans a)) (t.cat q a)
    (t.cat r (s.right.trans a)) (t.cat s a) (t.sub a)
  braid p a := v.braid (t.cat p a) (t.sub a)
  lunit s :=
    (((b.pull_unit u t.empty).wr rfl).seq (b.mul_congr t.empty rfl rfl)).transfer .rfl
      (v.lunit (t.sub s))
  runit s :=
    (((b.pull_unit u t.empty).wl rfl).seq (b.mul_congr rfl t.empty rfl)).transfer .rfl
      (v.runit (t.sub s))

theorem Agrees.pull (h : Agrees F b b') (t : Takes G F u)
    (eq : ∀ A, A ⊆ G → u A = u' A) {e : u' ∅ = ∅} :
    Agrees G (b.pull u t.empty) (b'.pull u' e) :=
  ⟨fun s => (h.obj (t.sub s)).trans (congrArg b'.v (eq _ s)),
   (pull_unit ..).trans (h.unit.trans (pull_unit ..).symm),
   fun p s => (h.mul (t.cat p s) (t.sub s)).trans
     (b'.mul_congr (eq _ (p.left.trans s)) (eq _ (p.right.trans s)) (eq _ s))⟩

theorem IsHom.pull {f : ∀ A, Mor (b.v A) (b'.v A)}
    (h : IsHom F b b' f) (t : Takes G F u) :
    IsHom G (b.pull u t.empty) (b'.pull u t.empty) fun A => f (u A) where
  unit := ((pull_unit b u t.empty).seq (congr_f t.empty)).transfer (pull_unit ..) h.unit
  mul p s := h.mul (t.cat p s) (t.sub s)
where
  congr_f {A B} (e : A = B) : ArrowEq (f A) (f B) := by cases e; exact .rfl

omit [DecidableEq β] in
def reindex (b : Book N α) (f : β → α) : Book N β :=
  b.pull (Finset.image f) (Finset.image_empty _)

theorem takes_image {f : β → α} (hi : Set.InjOn f G) (hs : G.image f ⊆ F) :
    Takes G F (Finset.image f) where
  sub s := (Finset.image_subset_image s).trans hs
  cat p s := by
    refine ⟨Finset.disjoint_left.mpr ?_, by rw [← Finset.image_union, p.eq]⟩
    intro x hx hy
    obtain ⟨y,a,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,b,e⟩ := Finset.mem_image.mp hy
    cases hi (s (p.right b)) (s (p.left a)) e
    exact Finset.disjoint_left.mp p.disj a b

end

end Book

end OAI.NumberTheory.Langlands.LatticeModifications
