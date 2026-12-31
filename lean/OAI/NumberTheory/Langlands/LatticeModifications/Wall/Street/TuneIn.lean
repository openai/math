module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Alignment
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Amp
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Fire

/-!
# Tune into a radio alignment
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

variable {D : Setting R} {r : Reading D O} {aim : D.Stone → R.JAll}

private lemma baseScan {y} (x : (pool M u).space A) :
    (S.forget le_top).app y = (scan M u ≫ O.spBase).app x ↔
      Sound M ((includePool M u).app x) y :=
  let e := congrArg O.base.app x.val.prop
  ⟨(·.trans e.symm),(·.trans e)⟩

private lemma Medium.clearX (m : Medium c M u k) :
    ClearX c.a (scan M u ≫ O.spBase) := by
  intro A _ x y hy
  have h := m.clear _ (Dock.all R.p A) ((pool_vanish x).le.trans bot_le) y ((baseScan x).mp hy)
  have ht : frequency c M ((includePool M u).app x) = 0 := by
    have hh := M.param_sp x.val
    exact (congrArg (fun t => T.eval t _) hh).trans (congrFun T.eval_zero _)
  rw [ht, Dock.bar, WittVector.teichmuller_zero, sub_zero] at h
  exact h

private lemma lift_act (a : M.gd.arr A) (x y : M.special.space A)
    (hx : M.spIncl.app x = M.gd.src.app a)
    (hy : M.spIncl.app y = M.gd.tgt.app a) :
    ∃ b : M.special.gd.arr A, M.special.gd.src.app b = x ∧
      M.special.gd.tgt.app b = y ∧ b.actor = a.actor := by
  have : a.actor.Fits (M.special.input.app x) := by
    rw [← M.equivariant_spIncl.inputs, hx]; exact a.fits
  refine ⟨⟨x,a.actor,this⟩, rfl, spIncl_inj ?_, rfl⟩
  exact (M.equivariant_spIncl.act _ x this).trans
    ((M.act.act_congr rfl hx).trans hy.symm)

lemma tune_in [ChartedAPI R.k]
    (hm : Charted M.special.space) (ha : Charted M.special.gd.arr)
    (m : Medium c M u k)
    {g : (pool M u).space ⟶ Door R k}
    (hg : Echo c.i r aim (scan M u) g)
    (lit : Lit r (scan M u)) :
    ∃ ρ : Radio c M u k, Aligned ρ r aim := by
  let i := includePool M u
  let s : Beam M u k := fun x h => g.app (join_pool m.cap x h).choose
  have hs {A : R.Alg} [PerfectRing A R.p] (y : (pool M u).space A) (x : M.space A)
      (e : i.app y = x) (h) :
      s x h = g.app y :=
    congrArg _ (includePool_inj ((join_pool m.cap x h).choose_spec.trans e.symm))
  have hp := charted_pool (u := u) hm
  refine ⟨⟨m, s, ?_, ?_, ?_⟩, g, hg, fun y => (hs y _ rfl (pool_vanish y)).symm⟩
  · intro A B _ _ x f h h'
    obtain ⟨y,rfl⟩ := join_pool m.cap x h
    rw [hs y _ rfl h, hs _ _ (i.naturality f y) h', g.naturality]
  · intro A _ a h h' le
    obtain ⟨x,hx⟩ := join_pool m.cap _ h
    obtain ⟨y,hy⟩ := join_pool m.cap _ h'
    obtain ⟨b,bx,by',ba⟩ := lift_act a x.val y.val hx hy
    rw [hs x _ hx h, hs y _ hy h', ←ba]
    exact Echo.amp M.special hm ha hp hg lit m.lt le b x y bx by'
  · intro A _ x h y hy cl
    obtain ⟨z,rfl⟩ := join_pool m.cap _ h
    rw [hs z _ rfl h]
    exact hg.fire hp m.pos m.high m.clearX lit z y ((baseScan z).mpr hy) cl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
