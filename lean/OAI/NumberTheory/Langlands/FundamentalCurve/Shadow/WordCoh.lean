module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stable
public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-!
# Word embeddings and coherence

The `Reorder` relation amounts to a context isomorphism respecting
slots, with arrow the coherence of that isomorphism.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

variable {V : Type} {P : Pool V}

namespace Pool.Word

variable {u v : P.Word}

private theorem has_emb (h : u.rows ⊆ v.rows) :
    ∃ e : u.ctx.Emb v.ctx, ∀ i, v.slot (e i) = u.slot i := by
  choose f hf using fun i => mem_rows.mp (h (u.slot_mem_rows i))
  refine ⟨⟨f, fun i j p => u.injective ?_, fun i => ?_⟩, hf⟩
  · rw [← hf, ← hf, p]
  · rw [← v.label, ← u.label, hf]

/-- Context embedding matching the rows. -/
noncomputable def emb (h : u.rows ⊆ v.rows) : u.ctx.Emb v.ctx :=
  (has_emb h).choose

theorem slot_emb (h : u.rows ⊆ v.rows) (i) :
    v.slot (emb h i) = u.slot i :=
  (has_emb h).choose_spec i

theorem emb_eq (h : u.rows ⊆ v.rows) (e : u.ctx.Emb v.ctx)
    (he : ∀ i, v.slot (e i) = u.slot i) : emb h = e :=
  Ctx.Emb.ext fun i => v.injective ((slot_emb h i).trans (he i).symm)

theorem rows_eq_iff :
    u.rows = v.rows ↔ ∃ e : u.ctx.Iso v.ctx, ∀ i, v.slot (e i) = u.slot i := by
  constructor
  · intro h
    refine ⟨⟨⟨emb h.le, emb h.ge, ?_, ?_⟩, (emb h.le).lab⟩, slot_emb h.le⟩
    · intro i
      exact u.injective ((slot_emb h.ge _).trans (slot_emb h.le i))
    · intro i
      exact v.injective ((slot_emb h.le _).trans (slot_emb h.ge i))
  · rintro ⟨e, he⟩
    ext i
    rw [mem_rows, mem_rows, ← e.equiv.exists_congr_right]
    simp only [he]

end Pool.Word

namespace Screen.Reorder

open Ctx.Iso

variable {C : Ac.{0}} [Tensor C] {L : V → C}

@[ext] private structure Fill (P : Pool V) (X : Ctx V) where
  slot : X.pos → P.I
  inj : Function.Injective slot
  label : ∀ i, P.wire (slot i) = X.lab i

variable {X Y Z : Ctx V}

namespace Fill

private def w (f : Fill P X) : P.Word := ⟨X, f.slot, f.inj, f.label⟩

private def unit : Fill P .one := ⟨Empty.elim, (by intro i; cases i), by intro i; cases i⟩

private def pair (f : Fill P X) (g : Fill P Y) (d : Disjoint f.w.rows g.w.rows) :
    Fill P (X.pair Y) :=
  ⟨_, (f.w.pair g.w d).injective, (f.w.pair g.w d).label⟩

private def sub (f : Fill P Y) (e : X.Emb Y) : Fill P X :=
  ⟨_, f.inj.comp e.injective, fun i => (f.label _).trans (e.lab i)⟩

private theorem split (f : Fill P (X.pair Y)) : ∃ a b d, f = pair a b d := by
  refine ⟨f.sub (.inl ..), f.sub (.inr ..), Finset.disjoint_left.mpr ?_, ?_⟩
  · intro k h h'
    obtain ⟨i, rfl⟩ := Pool.Word.mem_rows.mp h
    obtain ⟨j, he⟩ := Pool.Word.mem_rows.mp h'
    cases (f.inj (show f.slot (.inr j) = f.slot (.inl i) from he))
  · apply Fill.ext
    funext i
    cases i <;> rfl

private theorem empty (f : Fill P .one) : f = unit :=
  Fill.ext (funext fun i => by cases i)

private theorem aux (e : X.Iso Y) :
    ∀ (f : Fill P X) (g : Fill P Y), (∀ i, g.slot (e i) = f.slot i) →
        Reorder f.w g.w (e.coh L) := by
  induction e using Ctx.Iso.induction <;> intro f g he
  case refl =>
    obtain rfl : g = f := Fill.ext (funext he)
    rw [coh_refl]
    exact .refl ..
  case trans e r p q =>
    rw [coh_trans]
    exact (p f (g.sub r.emb) he).trans (q _ g (fun _ => rfl))
  case symm e p =>
    rw [coh_symm]
    refine (p g f ?_).symm
    intro i
    rw [← he]
    exact congrArg g.slot (e.equiv.symm_apply_apply i)
  case pair e r p q =>
    rw [coh_pair]
    obtain ⟨a,b,d,rfl⟩ := f.split
    obtain ⟨s,t,c,rfl⟩ := g.split
    exact .pair d c (p a s (fun i => he (.inl i))) (q b t (fun i => he (.inr i)))
  case assoc =>
    rw [coh_assoc]
    obtain ⟨ab,c,d,rfl⟩ := f.split
    obtain ⟨s,tu,d',rfl⟩ := g.split
    obtain ⟨a,b,x,rfl⟩ := ab.split
    obtain ⟨t,u,y,rfl⟩ := tu.split
    have hs : s = a := Fill.ext (funext fun i => he (.inl (.inl i)))
    have ht : t = b := Fill.ext (funext fun i => he (.inl (.inr i)))
    have hu : u = c := Fill.ext (funext fun i => he (.inr i))
    subst s t u
    exact .assoc a.w b.w c.w x d y d'
  case braid =>
    rw [coh_braid]
    obtain ⟨a,b,d,rfl⟩ := f.split
    obtain ⟨t,s,c,rfl⟩ := g.split
    have hs : s = a := Fill.ext (funext fun i => he (.inl i))
    have ht : t = b := Fill.ext (funext fun i => he (.inr i))
    subst s t
    exact .braid a.w b.w d c
  case lunit =>
    rw [coh_lunit]
    obtain ⟨a,b,d,rfl⟩ := f.split
    have ha := a.empty
    have hb : g = b := Fill.ext (funext fun i => he (.inr i))
    subst a g
    exact .left b.w d
  case runit =>
    rw [coh_runit]
    obtain ⟨a,b,d,rfl⟩ := f.split
    have hb := b.empty
    have ha : g = a := Fill.ext (funext fun i => he (.inl i))
    subst b g
    exact .right a.w d

end Fill

variable {u v : P.Word}

/-- Slot-matching coherence is a reorder. -/
theorem of_slots (e : u.ctx.Iso v.ctx) (he : ∀ i, v.slot (e i) = u.slot i) :
    Reorder u v (e.coh L) :=
  Fill.aux e ⟨_,u.injective,u.label⟩ ⟨_,v.injective,v.label⟩ he

theorem exists_of_rows_eq (L : V → C) (h : u.rows = v.rows) :
    ∃ g : IsoA (u.objAt L) (v.objAt L), Reorder u v g := by
  obtain ⟨e, he⟩ := Pool.Word.rows_eq_iff.mp h
  exact ⟨_, of_slots e he⟩

theorem slots {g : IsoA (u.objAt L) (v.objAt L)} (h : Reorder u v g) :
    ∃ e : u.ctx.Iso v.ctx, (∀ i, v.slot (e i) = u.slot i) ∧ e.coh L = g := by
  induction h with
  | refl => exact ⟨.refl _, fun _ => rfl, coh_refl ..⟩
  | trans _ _ p q =>
    obtain ⟨e,he,rfl⟩ := p
    obtain ⟨f,hf,rfl⟩ := q
    exact ⟨e.trans f, fun i => (hf _).trans (he i), coh_trans ..⟩
  | symm _ p =>
    obtain ⟨e,he,rfl⟩ := p
    refine ⟨e.symm, fun i => ?_, coh_symm ..⟩
    rw [← he]
    exact congrArg _ (e.equiv.apply_symm_apply i)
  | pair _ _ _ _ p q =>
    obtain ⟨e,he,rfl⟩ := p
    obtain ⟨f,hf,rfl⟩ := q
    refine ⟨e.pair f, ?_, coh_pair ..⟩
    rintro (i|i)
    · exact he i
    · exact hf i
  | assoc u v w =>
    refine ⟨.assoc u.ctx v.ctx w.ctx, ?_, coh_assoc ..⟩
    rintro ((_|_)|_) <;> rfl
  | braid u v =>
    refine ⟨.braid u.ctx v.ctx, ?_, coh_braid ..⟩
    rintro (_|_) <;> rfl
  | left u =>
    refine ⟨.lunit u.ctx, ?_, coh_lunit ..⟩
    rintro (i|i)
    · cases i
    · rfl
  | right u =>
    refine ⟨.runit u.ctx, ?_, coh_runit ..⟩
    rintro (i|i)
    · rfl
    · cases i

theorem unique_iso {g g' : IsoA (u.objAt L) (v.objAt L)}
    (h : Reorder u v g) (h' : Reorder u v g') : g = g' := by
  obtain ⟨e, he, rfl⟩ := h.slots
  obtain ⟨e', he', rfl⟩ := h'.slots
  have : e = e' := Ctx.Iso.ext fun i => v.injective ((he i).trans (he' i).symm)
  subst e'
  rfl
