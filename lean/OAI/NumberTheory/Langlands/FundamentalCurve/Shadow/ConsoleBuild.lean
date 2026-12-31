module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.HaveConsole
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.WordCoh
import OAI.NumberTheory.Langlands.Active.InsertActive
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AbelEnd
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Console construction

Take the ring direct limit over the preorder of words (ordered by
support); maps use row inclusions and tensor insertion.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

open scoped Ac
open Pool.Word

variable {V : Type} {P : Pool V}
variable {C : Ac.{0}} [Tensor C] (L : V → C)

local instance : Preorder P.Word := Preorder.lift rows
local instance : Nonempty P.Word := ⟨P.emptyWord⟩

local instance : IsDirectedOrder P.Word := by
  classical
  constructor
  intro u v
  obtain ⟨w, hw⟩ := P.exists_word (u.rows ∪ v.rows)
  refine ⟨w, show u.rows ⊆ w.rows from ?_, show v.rows ⊆ w.rows from ?_⟩
  · rw [hw]; exact Finset.subset_union_left
  · rw [hw]; exact Finset.subset_union_right

private abbrev E (u : P.Word) := Mor (u.objAt L) (u.objAt L)

private def widen (u v : P.Word) (h : u ≤ v) : E L u →+* E L v where
  toFun := (Active.id C).insert (emb h) L
  map_add' := (Active.id C).insert_add (emb h) L
  map_zero' := (Active.id C).insert_zero (emb h) L
  map_mul' f g := (Active.id C).insert_seq (emb h) L g f
  map_one' := (Active.id C).insert_aid (emb h) L


private theorem widen_eq (u v : P.Word) (h : u ≤ v) (e : u.ctx.Emb v.ctx)
    (he : ∀ i, v.slot (e i) = u.slot i) (x : E L u) :
    widen L u v h x = (Active.id C).insert e L x :=
  (emb_eq h e he) ▸ rfl

local instance : DirectedSystem (E (P := P) L) (widen L · · ·) where
  map_self {u} x :=
    (widen_eq L _ _ _ (.refl _) (fun _ => rfl) _).trans
      ((Active.id C).insert_refl u.ctx L x)
  map_map {w v u} h g x := by
    refine Eq.trans ?_ (widen_eq L _ _ _ ((emb h).trans (emb g))
      (fun i => (slot_emb g _).trans (slot_emb h i)) _).symm
    exact ((Active.id C).insert_trans (emb h) (emb g) L x).symm

variable (P) in
private abbrev R := DirectLimit (E (P := P) L) (widen L)

private def putWord (u : P.Word) : E L u →+* R P L :=
  DirectLimit.Ring.of _ _ u

private theorem cover (x : R P L) : ∃ u f, putWord L u f = x := by
  induction x using DirectLimit.induction with | _ u f => exact ⟨u,f,rfl⟩

private theorem put_widen {u v : P.Word} (h : u ≤ v) (f : E L u) :
    putWord L v (widen L u v h f) = putWord L u f :=
  DirectLimit.Ring.of_f h f

private theorem put_insert (u v : P.Word) (e : u.ctx.Emb v.ctx)
    (he : ∀ i, v.slot (e i) = u.slot i) (f : E L u) :
    putWord L v ((Active.id C).insert e L f) = putWord L u f := by
  have h : u ≤ v := by
    intro i hi
    obtain ⟨j,rfl⟩ := mem_rows.mp hi
    exact mem_rows.mpr ⟨_,he j⟩
  rw [← widen_eq L u v h e he]
  exact put_widen L h f

private theorem put_pair (u v : P.Word) (d) (f : E L u) (g : E L v) :
    putWord L (u.pair v d) (f ⊗ₐ g) = putWord L u f * putWord L v g ∧
    putWord L (u.pair v d) (f ⊗ₐ g) = putWord L v g * putWord L u f := by
  let w := u.pair v d
  have lf : putWord L w (f ▷ₐ v.objAt L) = putWord L u f := by
    have h := put_insert L u w (.inl _ v.ctx) (fun _ => rfl) f
    rw [(Active.id C).insert_inl] at h
    exact h
  have rg : putWord L w (u.objAt L ◁ₐ g) = putWord L v g := by
    have h := put_insert L v w (.inr u.ctx _) (fun _ => rfl) g
    rw [(Active.id C).insert_inr] at h
    exact (congrArg (putWord L w) ((Active.id C).wl_passive _ g).symm).trans h
  rw [← lf, ← rg, ← map_mul, ← map_mul]
  exact ⟨congrArg (putWord L w) (wl_seq_wr f g).symm, congrArg (putWord L w) (wr_seq_wl f g).symm⟩

private def moveR (p : P.Move) : R P L →+* R P L :=
  DirectLimit.Ring.lift _ _ _ (fun u => putWord L (u.move p))
    (fun u v h f => put_insert L (u.move p) (v.move p) (emb (u := u) (v := v) h)
      (fun i => congrArg p (slot_emb (u := u) (v := v) h i)) f)

private theorem move_put (p : P.Move) (u) (f : E L u) :
    moveR L p (putWord L u f) = putWord L (u.move p) f := rfl

private theorem move_congr {p q : P.Move} (u) (h : ∀ i ∈ Pool.Word.rows u, p i = q i)
    (f : E L u) : moveR L p (putWord L u f) = moveR L q (putWord L u f) := by
  have hh := put_insert L (u.move q) (u.move p) (.refl u.ctx)
    (fun i => h _ (slot_mem_rows u i)) f
  rw [Active.insert_refl] at hh
  exact hh

private theorem put_coh (u v : P.Word) (e : u.ctx.Iso v.ctx)
    (he : ∀ i, v.slot (e i) = u.slot i) (f : E L u) :
    putWord L v ((e.coh L).inv ≫ₐ f ≫ₐ (e.coh L).hom) = putWord L u f := by
  have h := put_insert L u v e.emb he f
  rw [Active.insert_iso] at h
  exact h

private theorem widen_def (u v : P.Word) (h : u ≤ v) :
    ∃ (s : Ctx V) (i : IsoA ((u.objAt L) ⊗ₒ s.eval L) (v.objAt L)),
      ∀ f, widen L u v h f = i.inv ≫ₐ f ▷ₐ (s.eval L) ≫ₐ i.hom :=
  let t := (emb (u := u) (v := v) h).split
  ⟨t.rest, t.iso.coh L, fun _ => rfl⟩

variable {L}
variable {k : Type} [CommRing k] {sm : k → (X : C) → Mor X X}
variable (valid : Console.Valid L sm)
include valid

private theorem faith (t : Shape) (w : t.pos → V) :
    (tRight (t.eval (fun x => L (w x)))).Faithful := by
  induction t with
  | one =>
    rintro X Y f g (h : f ▷ₐ tUnit C = _)
    exact (tRUnit X).hom_isIso.cancel_left.mp (by rw [← tRUnit_nat, ← tRUnit_nat, h]; rfl)
  | leaf => exact valid.faithful _
  | pair t u a b =>
    let T := t.eval (fun x => L (w (.inl x)))
    let U := u.eval (fun x => L (w (.inr x)))
    rintro X Y f g (h : f ▷ₐ (T ⊗ₒ U) = g ▷ₐ (T ⊗ₒ U))
    apply a (fun x => w (.inl x))
    apply b (fun x => w (.inr x))
    change f ▷ₐ T ▷ₐ U = g ▷ₐ T ▷ₐ U
    apply (tAssoc Y T U).hom_isIso.cancel_right.mp
    rw [tAssoc_nat, tAssoc_nat, tMap_aid, h]

private theorem inj (u : P.Word) : Function.Injective (putWord L u) := by
  refine DirectLimit.mk_injective (f := widen L) ?_ u
  intro v w h f g e
  obtain ⟨s,i,hi⟩ := widen_def L v w h
  rw [hi, hi, i.inv_isIso.cancel_left, i.hom_isIso.cancel_right] at e
  exact faith valid s.shape s.lab e

private theorem put_sm (u : P.Word) (a : k) :
    putWord L u (sm a _) = putWord L P.emptyWord (sm a _) := by
  have h : P.emptyWord ≤ u := by
    show P.emptyWord.rows ⊆ u.rows
    simp
  obtain ⟨s,i,hi⟩ := widen_def L _ _ h
  rw [← put_widen L h, hi, ← valid.tensor, valid.nat, i.inv_hom_seq]

variable (P) in
@[implicit_reducible] private def alg (H : Console.Valid L sm) : Algebra k (R P L) := by
  let X := P.emptyWord.objAt L
  let g : k →+* Mor X X :=
    { toFun := fun a => sm a X
      map_one' := H.one X
      map_add' := fun a b => H.add a b X
      map_zero' := by
        have h := H.add 0 0 X
        rw [zero_add] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      map_mul' := fun a b => H.mul a b X }
  refine ((putWord L P.emptyWord).comp g).toAlgebra' ?_
  intro a x
  obtain ⟨u,f,rfl⟩ := cover L x
  change putWord L P.emptyWord (sm a _) * _ = _ * putWord L P.emptyWord (sm a _)
  rw [← put_sm H u, ← map_mul, ← map_mul]
  exact congrArg (putWord L u) (H.nat a f).symm

variable (P) in
omit valid in
public theorem Console.Valid.exists_console (H : Console.Valid L sm) :
    ∃ D : Console P L sm, D.Faithful := by
  let := alg P H
  have hs (u : P.Word) (a : k) : putWord L u (sm a _) = algebraMap k _ a := put_sm H u a
  let sub (u : P.Word) : Subalgebra k (R P L) :=
    { (putWord L u).range with
      algebraMap_mem' := fun a => ⟨_, hs u a⟩ }
  have mono : Monotone sub := by
    rintro u v h _ ⟨f,rfl⟩
    exact ⟨_, put_widen L h f⟩
  choose word hw using P.exists_word
  have self (u : P.Word) : sub (word u.rows) = sub u :=
    le_antisymm (mono (hw _).le) (mono (hw _).ge)
  have mem (u : P.Word) (f : E L u) :
      putWord L u f ∈ sub (word u.rows) := by rw [self]; exact ⟨_, rfl⟩
  let d : Model k P := {
    R := R P L
    onWord := fun s => sub (word s)
    mono := fun a b h => mono (show (word a).rows ⊆ (word b).rows by rwa [hw, hw])
    cover x := by obtain ⟨u,f,rfl⟩ := cover L x; exact ⟨_, mem u f⟩
    commute := by
      rintro s t _ _ ⟨f,rfl⟩ ⟨g,rfl⟩ h
      obtain ⟨a,b⟩ := put_pair L (word s) (word t) (by rwa [hw,hw]) f g
      exact a.symm.trans b
    move := fun p =>
      { moveR L p with
        commutes' := fun a =>
          (move_put L p P.emptyWord (sm a _)).trans (hs _ _) }
    move_mem := by
      rintro s _ p ⟨f,rfl⟩
      have h := mem ((word s).move p) f
      rw [Pool.Word.rows_move, hw] at h
      exact h
    move_congr := by
      rintro s _ p q ⟨f,rfl⟩ h
      exact move_congr L (word s) (by rwa [hw]) f
    move_one x := by obtain ⟨u,f,rfl⟩ := cover L x; rfl
    move_mul p q x := by obtain ⟨u,f,rfl⟩ := cover L x; rfl }
  exact ⟨{
    model := d
    put := fun u => putWord L u
    mem := mem
    exists_put := by
      intro u x h
      change x ∈ sub (word u.rows) at h
      rw [self] at h
      exact h
    aid := fun u => map_one (putWord L u)
    add := fun u f g => map_add (putWord L u) f g
    seq := fun u f g => map_mul (putWord L u) g f
    scalar := hs
    pair := fun u v h f g => (put_pair L u v h f g).1
    move := fun u p => move_put L p u
    coh := fun {u v} => put_coh L u v }, inj H⟩
