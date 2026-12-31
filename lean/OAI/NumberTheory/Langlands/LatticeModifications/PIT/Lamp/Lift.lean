module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting

import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Lift annual torsion ranges to one-sided matrix factorizations

The range in lamp coefficients of any supported-payee endomorphism,
enlarged to contain the scalar image, has a supported presentation
as the range of the last factor in a one-sided factorization of
the scalar.

By eye richness; the witnesses can both be moved into the
permitted bank without changing the range. For this, note
that the scalar is invariant under storage moves, by
storage-innerness (moves realized by conjugation after adding
a unit wire) and scalar/whisker compatibility. Thus moving and
fixing the original range keeps both it and the scalar image
inside the witnessed range; hence equality by length.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp

open scoped Ac
variable {B : Bench} {p : Lamp B} {r : B.S.Region} {X : B.N}

private lemma fixed (a : p.Good) (X : B.N) (m : B.S.Move) :
    p.eye.store.move m (p.τ.app (p.eval X)) = p.τ.app (p.eval X) := by
  obtain ⟨r, t, h⟩ := p.eye.store.exists_tiny (p.τ.app (p.eval X))
  obtain ⟨k, _, -, -, agr, agr'⟩ := B.S.extend m t
  obtain ⟨u, -, inner⟩ := p.eye.store.inner (t.sup (t.act m)) agr'
  rw [← h agr]
  have e := inner (p.τ.app (p.eval X))
  apply (p.eval.map_isIso (tRUnit X).hom_isIso).epic.cancel.mp
  rw [← p.eye.active.wr_unit, ← p.eye.active.wr_unit]
  congr 1
  apply (p.eye.active.wlIso X u).hom_isIso.epic.cancel.mp
  refine e.symm.trans ?_
  have n : p.eye.active.wl X u.hom ≫ₐ p.τ.app (p.eval (X ⊗ₒ tUnit B.N)) =
      p.τ.app (p.eval (X ⊗ₒ tUnit B.N)) ≫ₐ p.eye.active.wl X u.hom := p.τ.natural _
  rw [a.wr] at n
  exact n.symm

theorem Good.tor_lift (a : p.Good) (b : B.S.Bank r)
    {h : B.Arr X X} (s : B.s.Supports r h) :
    ∃ f g : B.Arr X X, B.s.Supports r f ∧ B.s.Supports r g ∧
      (p.eye.map f).range = (p.eye.map h).range ⊔ p.deep (p.eval X) ∧
      p.eye.map g ≫ₐ p.eye.map f = p.τ.app _ := by
  obtain ⟨f,F⟩ := a.rich.range ((p.eye.map h).range ⊔ p.deep (p.eval X))
  obtain ⟨u,U⟩ := a.rich.factor (p.eye.map h) (p.eye.map f) (by rw [F]; exact le_sup_left)
  obtain ⟨g,G⟩ := a.rich.factor (p.τ.app (p.eval X)) (p.eye.map f) (by rw [F]; exact le_sup_right)
  obtain ⟨_, tiny, sub, S⟩ := s.shrink
  obtain ⟨m, agr, covers, -⟩ := b.fresh tiny
  have cover := covers.trans (sup_le sub le_rfl)
  have U' := congrArg (p.eye.store.move m) U
  have G' := congrArg (p.eye.store.move m) G
  rw [Stored.move_seq, ← p.eye.map_move, ← p.eye.map_move,
      ← p.eye.map_move, S.fix agr] at U'
  rw [Stored.move_seq, ← p.eye.map_move, ← p.eye.map_move, fixed a] at G'
  refine ⟨_, _, (B.s.supports_move ..).mono cover, (B.s.supports_move ..).mono cover, ?_, G'⟩
  have l : (p.eye.map f).range ≤ (p.eye.map (B.s.move m f)).range := by
    rw [F, deep, ← U', ← G', Mor.range_seq, Mor.range_seq]
    exact sup_le (Mor.push_le_range ..) (Mor.push_le_range ..)
  rcases l.eq_or_lt with e|lt
  · exact e.symm.trans F
  · have z := p.eye.cost_move m f
    rw [Bench.Eye.cost, Bench.Eye.cost, div_left_inj' p.eye.scale_pos.ne'] at z
    exact ((len_faithful _).sb_strictMono _ lt).ne' z |>.elim

/-- Thus two choices with the same range factor through each
other by supported maps in the lamp. -/
theorem Good.bank_factor (a : p.Good) (b : B.S.Bank r) {Y Z : B.N}
    {f : B.Arr X Y} {g : B.Arr Z Y}
    (sf : B.s.Supports r f) (sg : B.s.Supports r g)
    (h : (p.eye.map f).range ≤ (p.eye.map g).range) :
    ∃ k : B.Arr X Z, B.s.Supports r k ∧
      p.eye.map k ≫ₐ p.eye.map g = p.eye.map f := by
  obtain ⟨k,e⟩ := a.rich.factor _ _ h
  obtain ⟨_, t, l, f₀⟩ := sf.shrink
  obtain ⟨_, u, i, g₀⟩ := sg.shrink
  obtain ⟨m, agr, covers, -⟩ := b.fresh (t.sup u)
  have cover := covers.trans (sup_le (sup_le l i) le_rfl)
  refine ⟨B.s.move m k, (B.s.supports_move ..).mono cover, ?_⟩
  have E := congrArg (p.eye.store.move m) e
  rw [Stored.move_seq, ← p.eye.map_move, ← p.eye.map_move, ← p.eye.map_move,
    (f₀.mono le_sup_left).fix agr, (g₀.mono le_sup_right).fix agr] at E
  exact E

theorem Good.divide (a : p.Good) (b : B.S.Bank r) {Y : B.N}
    {f : B.Arr X Y} (s : B.s.Supports r f)
    (h : (p.eye.map f).range ≤ p.deep (p.eval Y)) :
    ∃ k : B.Arr X Y, B.s.Supports r k ∧ p.eye.map k ≫ₐ p.τ.app _ = p.eye.map f := by
  obtain ⟨_,_,s₁,s₂,-,e⟩ := a.tor_lift b (B.s.supports_zero r Y Y)
  rw [← p.eye.map_seq] at e
  rw [← e]
  exact a.bank_factor b s (s₂.seq s₁) (by rw [e]; exact h)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
