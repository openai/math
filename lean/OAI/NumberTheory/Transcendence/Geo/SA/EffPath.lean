module

public import Mathlib.Topology.Subpath
public import OAI.NumberTheory.Transcendence.Geo.SA.PathRep
public import OAI.NumberTheory.Transcendence.Geo.SA.EffArithmetic
public import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-! # Algorithms on semialgebraic paths -/

public section

namespace OAI.NumberTheory.Transcendence.Effective.PathAlg

open scoped unitInterval
open Path.Homotopic

local macro "XTYPE " X:ident ", " t:term : term =>
  `(ECODE $X, ALL [TopologicalSpace $X], $t)

@[effect] lemma coe :
    Can (XTYPE X, ALL x y : X, INPUT p : Path x y, esa p) := by
  eff_intro' X x y p
  eff_change getE p
  eff

variable [ESABase]

@[effect] lemma refl :
    Can (XTYPE X, ALL x : X, esaC x ⟶ₑ getE (Path.refl x)) := by
  eff_intro' X x
  eff_change esa (fun _ : I => x)
  esa_eff

@[effect] lemma esa_symm : Can (esa unitInterval.symm) := by
  unfold unitInterval.symm
  esa_eff

@[effect] lemma symm :
    Can (XTYPE X, ALL x y : X, INPUT p : Path x y, getE p.symm) := by
  eff_intro' X x y p
  eff_change esa (fun t => p (σ t))
  esa_eff

omit [ESABase] in
@[effect] protected lemma cast :
    Can (XTYPE X, ALL x y x' y' : X, INPUT p : Path x y,
      ALL (h : x' = x) (k : y' = y), getE (p.cast h k)) := by
  eff_intro' X x y x' y' p h k
  eff_change getE p
  eff

@[effect] lemma trans :
    Can (XTYPE X, ALL x y z : X,
      INPUT (p : Path x y) (q : Path y z), getE (p.trans q)) := by
  eff_intro' X x y z p q
  eff_change esa (fun t => (p.trans q) t)
  simp only [Path.trans_apply]
  esa_eff

@[effect] lemma map :
    Can (XTYPE X, XTYPE Y,
      ALL x y : X, INPUT p : Path x y, SAINPUT f : X → Y,
      ALL h : Continuous f, getE (p.map h)) := by
  eff_intro' X Y x y p f h
  eff_change esa (fun t => f (p t))
  esa_eff

@[effect] lemma concat :
    Can (XTYPE X, INPUT n : ℕ,
      ALL v : Fin (n + 1) → X, esaC (v 0) ⟶ₑ
      INPUT p : (i : Fin n) → Path (v i.castSucc) (v i.succ),
        getE (Path.concat v p)) := by
  eff_intro' X
  eff_apply can_nat_induction
  · simp only [Path.concat_zero]
    eff_intro' v p
    eff_apply refl
    eff
  eff_intro' n +ih v (p,hp)
  rw [Path.concat_succ]
  eff_apply trans
  · eff_apply ih
    · eff_change esaC (v 0)
      eff
    · eff_intro i
      eff_apply hp i.castSucc
      eff
  · eff_apply hp (Fin.last n)
    eff

/-! ## Path classes -/

open Path.Homotopic.Quotient

local notation "Cls" => Path.Homotopic.Quotient
local notation "cl" => Path.Homotopic.Quotient.mk

omit [ESABase] in
@[effect] lemma cls_mk :
    Can (XTYPE X, ALL x y : X, INPUT p : Path x y, getE (cl p)) := by
  eff_intro' X x y p
  eff_use p
  · eff
  · rfl

omit [ESABase] in
@[effect] lemma cls_split :
    Can (XTYPE X, ALL x y : X,
      INPUT p : Cls x y, ALL A,
      eCase (INPUT q : Path x y, ALL _ : p = cl q, A) ⟶ₑ splitOnE p A) := by
  eff_intro' X x y (p,h) A +k
  eff_change A
  eff_obtain q hq := h
  eff_apply k q hq.symm
  eff

@[effect] lemma cls_refl :
    Can (XTYPE X, ALL x : X, esaC x ⟶ₑ getE (Path.Homotopic.Quotient.refl x)) := by
  simp only [← mk_refl]
  eff

@[effect] lemma cls_symm :
    Can (XTYPE X, ALL x y : X, INPUT p : Cls x y, getE p.symm) := by
  eff_intro' X x y p
  eff_destruct! p with [q]
  rw [← mk_symm]
  eff

@[effect] lemma cls_trans :
    Can (XTYPE X, ALL x y z : X,
      INPUT (p : Cls x y) (q : Cls y z), getE (p.trans q)) := by
  eff_intro' X x y z p q
  eff_destruct! p with [p]
  eff_destruct! q with [q]
  rw [← mk_trans]
  eff

omit [ESABase] in
@[effect] lemma cls_cast :
    Can (XTYPE X, ALL x y x' y' : X, INPUT p : Cls x y,
      ALL (h : x' = x) (k : y' = y), getE (p.cast h k)) := by
  eff_intro' X x y x' y' p h k
  eff_destruct! p with [q]
  rw [← mk_cast]
  eff

@[effect] lemma cls_map :
    Can (XTYPE X, XTYPE Y,
      ALL x y : X, INPUT p : Cls x y,
      ALL f : C(X,Y), esa f ⟶ₑ getE (p.map f)) := by
  eff_intro' X Y x y p f
  eff_destruct! p with [q]
  rw [← mk_map]
  eff

end OAI.NumberTheory.Transcendence.Effective.PathAlg
