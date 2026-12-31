module

public import OAI.NumberTheory.Langlands.LMS.Frame.Stamp.StampLMS

/-!
# Stamps are closed under deleting copy-invariant spectators

Every framed representative becomes exactly the represented point
after padding. This lets us descend through one frame at a time.
Also solar maps prolong canonically.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Frame

variable {C : Ac} [Tensor C] [Rows C]

def Deletes (S : LMS C) : Prop :=
  ∀ {A D} (x : S (A * D)), Match x x → ∃ y, pad D y = x

variable {S T : LMS C} {A D E : Row C} {x : S (A * D)} {y : S (A * E)}

theorem reflect_match (f : S.Embedding T) (h : Match (f x) (f y)) : Match x y := by
  apply dist_eq_zero.mp
  rw [← f.dist_map, dist_eq_zero]
  simpa only [Match, again, more, pad, rename, f.map_act, f.map_mul, f.map_zero] using h

theorem map_pad (R : S.Solar T) (x : S A) (D : Row C) : R (pad D x) = pad D (R x) := by
  have z : R (0 : S D) = 0 := dist_eq_zero.mp ((R.dist_zero 0).trans (dist_self _))
  rw [pad, pad, R.map_mul, z]

theorem map_match (R : S.Solar T) (h : Match x y) : Match (R x) (R y) := by
  simpa only [Match, again, more, rename, R.map_act, map_pad] using congrArg R.toFun h

namespace Stamp

variable [Rules S] (v : HasSpectators C) {X : Stamp S A}

theorem Rep.emb (h : X.Rep x) : emb S v x = pad D (S := sys S v) X := by
  refine ((rep_unit x D).eq_iff ((h.mul rep_zero).rename (.mulOne D))).mpr ?_
  apply S.act_injective (.mulAssoc ..)
  rw [Rules.unroll]
  exact h.agree h

theorem framed : (emb S v).Framed := by
  intro A X
  obtain ⟨D,x,h⟩ := single X
  exact ⟨D,x,h.emb v⟩

theorem deletes [Rules (sys S v)] : Deletes (sys S v) := by
  intro A D X hx
  obtain ⟨E,x,p⟩ := framed v X
  have hp : emb S v (S.act (.mulAssoc ..) x) = more E X := by
    rw [Embedding.map_act, p]; rfl
  have m : Match (more E X) X := (Rules.more_match ..).mpr hx
  obtain ⟨Y,h⟩ := issue <| reflect_match (emb S v)
    (x := S.act (.mulAssoc ..) x) (y := S.act (.mulAssoc ..) x)
    (by rw [hp]; exact m.trans m.symm)
  refine ⟨Y,(more_iso A D E).injective ?_⟩
  rw [more_pad, ← h.emb v, hp]

variable [Rules T] (R : S.Solar T)

omit [Rules S] in
theorem Rep.solarMap (h : X.Rep x) : (Stamp.unary R.toFun X).Rep (R x) :=
  h.unary R.toFun (map_match R)

def solar : (sys S v).Solar (sys T v) where
  toFun := unary R.toFun
  dist_le {A} (X Y : Stamp S A) := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    exact ((h.solarMap R).dist_eq (k.solarMap R)).trans_le
      ((R.dist_le x y).trans_eq (h.dist_eq k).symm)
  dist_zero {A} (X : Stamp S A) := by
    obtain ⟨D,x,h⟩ := X.single
    exact ((h.solarMap R).dist_eq rep_zero).trans
      ((R.dist_zero x).trans (h.dist_eq rep_zero).symm)
  map_shift X t := by
    obtain ⟨D,x,h⟩ := single X
    exact (((h.shift t).solarMap R).eq_iff ((h.solarMap R).shift t)).mpr (R.map_shift ..)
  map_act e X := by
    obtain ⟨D,x,h⟩ := single X
    exact (((h.act e).solarMap R).eq_iff ((h.solarMap R).act e)).mpr (R.map_act ..)
  map_sum m X Y := by
    obtain ⟨D,x,y,h,k⟩ := two X Y
    refine (((h.sum k m).solarMap R).eq_iff ((h.solarMap R).sum (k.solarMap R) m)).mpr ?_
    rw [both, both, R.map_act, R.map_sum]
  map_mul X Y := by
    obtain ⟨D,x,y,h,k⟩ := two X Y
    refine (((h.mul k).solarMap R).eq_iff ((h.solarMap R).mul (k.solarMap R))).mpr ?_
    rw [weave, weave, R.map_act, R.map_mul]

theorem emb_solar (x : S A) :
    emb T v (R x) = solar v R (emb S v x) :=
  ((rep_unit (R x) 1).eq_iff ((rep_unit x 1).solarMap R)).mpr (map_pad R x 1).symm

end Stamp
end OAI.NumberTheory.Langlands.LMS.Frame
