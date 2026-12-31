module

public import OAI.NumberTheory.Langlands.Sheet
public import OAI.NumberTheory.Langlands.Law.Branch.Cloud

/-! # Layout of a script and balance -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Branch

open scoped Ac
open Port Script NFlag

variable {A : Ac.{0}} [Tensor A] {α Y I : Type} {ε : α} {P X : A}

structure Chip (A : Ac.{0}) {α : Type} (ε : α) where
  obj : A
  op : α → Mor obj obj
  unit : op ε = aid obj

def Chip.HasTable (x : Chip A ε) (mul : α → α → Option α) : Prop :=
  ∀ a b, x.op a ≫ₐ x.op b = (mul a b).elim 0 x.op

structure Layout (I : Type) (x : Y → Chip A ε) (P X : A) where
  seed : Port P X
  slot : ∀ y, I → Port (x y).obj X
  isolate (y) (i) :
    ∃ (R : A) (q : Port R X), Apart (slot y i) q ∧ Through seed q ∧
      ∀ z j, (z,j) ≠ (y,i) → Through (slot z j) q
  move (u : Equiv.Perm I) : ∃ e : IsoA X X, seed.trans (ofIso e) = seed ∧
      ∀ y i, (slot y i).trans (ofIso e) = slot y (u i)

namespace Layout

open CategoryTheory.Langlands

variable {x : Y → Chip A ε} (L : Layout I x P X)

def turn (τ : Equiv.Perm Y) : Layout I (x ∘ τ) P X where
  seed := L.seed
  slot y := L.slot (τ y)
  isolate y i := by
    obtain ⟨R,q,h,g,a⟩ := L.isolate (τ y) i
    exact ⟨R,q,h,g,fun z j ne => a _ _ (by simpa using ne)⟩
  move u := by
    obtain ⟨e,h,f⟩ := L.move u
    exact ⟨e,h,fun y => f (τ y)⟩

def script : Script (Y × I) ε X where
  letter z a := (L.slot z.1 z.2).insert ((x z.1).op a)
  one z := by rw [Chip.unit, insert_aid]
  comm := by
    rintro ⟨y,i⟩ ⟨z,j⟩ ne _ _
    obtain ⟨_,_,h,-,g⟩ := L.isolate y i
    exact (h.right (g z j (Ne.symm ne))).comm ..

variable [Abel A] [TensorExact A]
  [Fintype α] [Fintype Y] [Fintype I] {n k : ℕ} {U V : Type} [Finite U] [Finite V]

/-- Flag on the grouped output arrays. -/
def out (F : NFlag n (Sb (copies (Tape α (Y × I) (U × V)) P))) :
    NFlag n (Sb (copies U (copies V X))) :=
  ((F.inflate (L.seed.array _)).feed L.script.feed).group (Equiv.refl _)

omit [Fintype α] [Fintype Y] [Fintype I] in
theorem free (F : NFlag n (Sb (copies U P))) :
    L.script.Free (F.inflate (L.seed.array _)) := by
  rintro ⟨y,i⟩ a
  obtain ⟨_,_,h,g,-⟩ := L.isolate y i
  exact (h.right g).symm.loss_array F _

variable [QLinear A]

theorem loss [DecidableEq Y] [DecidableEq I]
    (F : NFlag n (Sb (copies (Tape α (Y × I) (Y × V)) P)))
    (m : α → α → Option α) (i : I) (b : α)
    (hx : ∀ y, (x y).HasTable m)
    (h : F.MatLoss (control (fun t => (t.1,i)) (fun a => m a b)) k) :
    Loss (bipro.map (fun y =>
      ((L.slot y i).trans (rep V X)).insert ((x y).op b))) (L.out F) (L.out F) k := by
  have c := L.script.loss_control (K := Y × V) (fun t => (t.1,i)) (fun a => m a b)
    (fun t => (L.slot t.1 i).insert ((x t.1).op b)) (by
      rintro ⟨y,_⟩ a
      change (L.slot y i).insert _ ≫ₐ _ = _
      rw [← insert_seq, hx]
      cases m a b
      · simp
      · rfl) (h.inflate L.seed)
  simp only [insert_trans, insert_rep]
  exact c.map_group (Equiv.refl _)

abbrev leafSlots (V : Type) [Finite V] (y : Y) (i : I) :=
  (L.slot y i).trans (rep V X)

variable (F : NFlag n (Sb (copies (Tape α (Y × I) (U × V)) P)))
  (o : LinearOrder U) (z : U)

/-- Requests that translate within groups. -/
abbrev shuffle (α Y : Type) (K : Type) (u : Equiv.Perm I) :=
  twist α K ((Equiv.refl Y).prodCongr u)

private theorem lift_shuffle (u : Equiv.Perm I) (e : IsoA X X)
    (a : L.seed.trans (ofIso e) = L.seed)
    (d : ∀ y i, (L.slot y i).trans (ofIso e) = L.slot y (u i))
    (m : F.MatLoss (shuffle α Y _ u.symm) k) :
    Loss (bipro.map (fun _ => e.hom)) ((L.out F).head o z) ((L.out F).head o z) k := by
  have l := L.script.loss_translate ((Equiv.refl Y).prodCongr u) e (by
      rintro ⟨y,i⟩ b
      change (ofIso e).insert ((L.slot y i).insert _) = _
      rw [← insert_trans, d]; rfl)
    (by
      let Q := F.inflate (L.seed.array _)
      have h : Q.along (bipro.iso (fun _ => e)) = Q := by
        rw [← inflate_iso, ← array_iso]
        unfold Q
        rw [← inflate_trans, ← array_trans, a]
      have r := Q.along_zero (bipro.iso (fun _ => e))
      rw [h] at r
      exact r) (m.inflate L.seed)
  exact (l.map_group (Equiv.refl _)).head_map o z

variable {l : ℕ} (b : Blocks I l)

def RequestsShift (D : ℕ) : Prop :=
  ∀ j : ℕ, j < l →
    F.MatLoss (shuffle α Y _ (b.step j)) (D*(j+1)) ∧
    F.MatLoss (shuffle α Y _ (b.step j).symm) (D*(j+1))

private theorem tracks (D : ℕ) (h : RequestsShift F b D) (y : Y) :
    Tracks b (L.leafSlots V y) ((L.out F).head o z) D := by
  intro j hj
  let u := b.step j
  obtain ⟨e,a,d⟩ := L.move u
  refine ⟨bipro.iso (fun _ => e), fun i => ?_, Close.symm ((close_along_iff _ _).mpr ?_)⟩
  · unfold leafSlots
    rw [trans_assoc, ← array_iso, rep_array, ← trans_assoc, d]
  obtain ⟨m,t⟩ := h j hj
  refine ⟨L.lift_shuffle F o z u e a d t,
    L.lift_shuffle F o z u.symm e.symm ?_ ?_ m⟩
  · calc
      _ = (L.seed.trans (ofIso e)).trans (ofIso e.symm) := by rw [a]
      _ = _ := by simp [trans_assoc, ← ofIso_trans]
  · intro y i
    have eq := d y (u.symm i)
    rw [Equiv.apply_symm_apply] at eq
    rw [← eq]
    simp [trans_assoc, ← ofIso_trans]

variable [DecidableEq Y] [DecidableEq I]

omit [Abel A] [TensorExact A] [Fintype α] [QLinear A] in
theorem blank_lift {R : A} (q : Port R X) (y : Y) (i : I)
    (g : ∀ z j, (z,j) ≠ (y,i) → Through (L.slot z j) q) :
    ∃ t : Feed (Y × I → α) R, ∀ w,
      (L.script.blank (y,i)).act w = q.insert (t.act w) := by
  classical
  have lift (w) : ∃ v, (L.script.blank (y,i)).act w = q.insert v := by
    apply L.script.spell_induction (fun f => ∃ v, f = q.insert v)
    · exact ⟨_, (q.insert_aid).symm⟩
    · rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_, (insert_seq ..).symm⟩
    · rintro ⟨z,j⟩ hj
      obtain ⟨p,hp⟩ := g z j (Finset.mem_erase.mp hj).1
      change ∃ v, (L.slot z j).insert _ = _
      rw [← hp, insert_trans]
      exact ⟨_, rfl⟩
  choose a ha using lift
  obtain ⟨w,hw⟩ := (L.script.blank (y,i)).unit
  refine ⟨⟨Function.update a w (aid R), w, Function.update_self ..⟩, fun v => ?_⟩
  change _ = q.insert (Function.update a w (aid R) v)
  by_cases h : v = w
  · rw [h, hw, Function.update_self, q.insert_aid]
  rw [Function.update_of_ne h]; exact ha v

private theorem resettable (y : Y) (i : I)
    (m : ∀ a, F.MatLoss (reset ε _ (y,b.start) a) k) :
    ∃ (R : A) (q : Port R (copies V X)), Apart (L.leafSlots V y i) q ∧
      (∀ j, j ≠ i → Through (L.leafSlots V y j) q) ∧
      (i = b.start → ∃ M : NFlag n (Sb R),
        Close ((L.out F).head o z) (M.inflate q) k) := by
  obtain ⟨R,q,a,⟨p,hp⟩,g⟩ := L.isolate y i
  refine ⟨_,_,a.array V,fun j hj => ?_, ?_⟩
  · obtain ⟨c,hc⟩ := g y j (by simpa)
    unfold leafSlots
    exact ⟨c.trans (rep V R), by rw [trans_assoc, rep_array, ← trans_assoc, hc]⟩
  rintro rfl
  obtain ⟨t,ht⟩ := L.blank_lift q _ _ g
  refine ⟨(((F.inflate (p.array _)).feed t).group (Equiv.refl _)).head o z, ?_⟩
  rw [← inflate_head_group,
    feed_inflate _ _ q (L.script.blank (y,b.start)) ht,
    ← inflate_trans, ← array_trans, hp]
  exact Close.head
    ((L.script.close_blank (y,b.start) (L.free F)
      (fun a => (m a).inflate L.seed)).along _) o z

abbrev moveGroup (α I K : Type) (τ : Equiv.Perm Y) :=
  twist α K (τ.prodCongr (Equiv.refl I))

theorem cloud (D r : ℕ) (h : RequestsShift F b D)
    (y : Y) (m : ∀ a, F.MatLoss (reset ε _ (y,b.start) a) D)
    (τ : Equiv.Perm Y)
    (w : F.MatLoss (moveGroup α I _ τ) (D*r))
    (w' : F.MatLoss (moveGroup α I _ τ.symm) (D*r)) :
    CloudPair b (L.leafSlots V (τ y)) ((L.out F).head o z)
      (((L.turn τ).out F).head o z) D r where
  isolate i := (L.turn τ).resettable F o z b y i m
  original := L.tracks F o z b D h (τ y)
  other := (L.turn τ).tracks F o z b D h y
  close := Close.head
    ((L.script.close_turn (τ.prodCongr (Equiv.refl I))
      (w.inflate L.seed) (w'.inflate L.seed)).along _) o z

end Layout
end OAI.NumberTheory.Langlands.Law.Branch
