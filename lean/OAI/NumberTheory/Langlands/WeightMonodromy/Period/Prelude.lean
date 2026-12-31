module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Veil

/-!
# Source readings before the switch

A prelude is the scalar reading
high parts of the first dot product with Y, plus (in rank mode)
moved and negated second summands, plus tag combination. More
precisely, we apply the high-part or move per summand.

We compute the horizontal column. This will pass through a base change
(the switch), then trimming, before use in either of the two phases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

namespace Run

variable (r : Run) (M : ℕ → Type)

/-- Galois elements at which one does a test. -/
abbrev Face := ∀ i, M i → AbsGal r.P.F

/-- A prelude specification. -/
structure Play where
  face : r.Face M
  /-- Which shift the prelude is for. -/
  k : r.C.Tags
  /-- Tag coefficients. -/
  keys : r.C.Tags → r.Tincture M false
  pivot : ∃ j, keys j = 1

variable {r M}

namespace Play

open ArithmeticGeometry.Langlands

variable (F : r.Play M)

/-- Input digit operation for a dot-product summand. -/
def factor : (b : Bool) → r.Stamp M false b
  | false => r.kit.high false (fun i => r.cut i F.k)
  | true => if r.c.rank then r.kit.t false true else 0

def onset (b : Bool) : r.kit.Pen r.C.side M false :=
  r.kit.block r.C.side ((r.C.out b).trans r.C.src) (fun k =>
    (r.kit.coef b (fun i a => (r.P.sheet b).Y (F.face i a) k)).mul (F.factor b))

theorem onset_apply (b : Bool) (i a) (x : r.Page i) :
    F.onset b i a x =
    ∑ k, F.factor b i a (Word.mk _ ((r.P.sheet b).Y (F.face i a) k) * x (.src (b,k))) :=
  r.kit.block_apply ..

def prelude : r.kit.Pen r.C.side M false :=
  F.onset false + F.onset true +
  r.kit.block r.C.side r.C.tag (fun j => r.kit.coef false (F.keys j))

set_option backward.isDefEq.respectTransparency.types false in
theorem prelude_apply (i a) (x : r.Page i) :
    F.prelude i a x =
    F.onset false i a x + F.onset true i a x +
    ∑ j, Word.mk _ (F.keys j i a) * x (.tag j) := by
  rw [prelude, Post.add_apply, Post.add_apply, Kit.block_apply]
  rfl

theorem grip {k} (hk : F.keys k = 1) :
    Grips (.tag k : r.C.I) F.prelude := by
  apply Grips.one
  intro i a x y hxy
  have ho (b) : F.onset b i a x = F.onset b i a y := by
    rw [onset_apply, onset_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hxy (.src (b,l)) (by simp)]
  rw [prelude_apply, prelude_apply, ho, ho, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [hk, Pi.one_apply, Pi.one_apply, map_one, one_mul, one_mul]
  · intro j _ hne
    rw [hxy (.tag j) (by simp [hne]), sub_self]

end Play
end Run

namespace Postal

variable {R : Type} [Ring R] {r : Run} {M : ℕ → Type} (p : Postal r.kit M R)

/-- Output side digit factor: suffix on first; second muted in power case. -/
def cap (k : r.C.Tags) (b : Bool) : R :=
  if b then (if r.c.rank then 1 else 0)
  else p.hi false (fun i => r.cut i k)

def onsetCol (g : r.Face M) (b : Bool) : Matrix r.C.Ax Unit R :=
  asCol (fun k => p.coeff b (fun i a => (r.P.sheet b).Y (g i a) k))

def srcCol (g : r.Face M) (k : r.C.Tags) : Matrix r.C.Out Unit R :=
  r.C.stack (fun b => p.onsetCol g b * knob (p.cap k b))

def keyCol (v : r.C.Tags → r.Tincture M false) : Matrix r.C.Tags Unit R :=
  asCol (p.coeff false ∘ v)

local notation "ι" => inc (R := R)

private theorem ev_factor (F : r.Play M) (b) :
    p.ev (F.factor b) = p.cap F.k b := by
  cases b
  · rfl
  · rw [Run.Play.factor, cap, ite_eq_left rfl]
    split
    · rw [ev_t]
    · rw [map_zero]

private theorem col_onset (F : r.Play M) (b) :
    p.col _ (F.onset b) =
    ι r.C.src * (ι (r.C.out b) * (p.onsetCol F.face b * knob (p.cap F.k b))) := by
  erw [← Matrix.mul_assoc, inc_mul_inc, Run.Play.onset, col_block]
  congr 1
  ext i j
  rw [mul_sc_apply, onsetCol, asCol_apply, asCol_apply,
    ← p.ev_factor F b]
  exact p.ev_mul (r.kit.coef b _) (F.factor b)

private theorem srcCol_eq (g : r.Face M) (k : r.C.Tags) :
    p.srcCol g k =
      ι (r.C.out false) * (p.onsetCol g false * knob (p.cap k false)) +
      ι (r.C.out true) * (p.onsetCol g true * knob (p.cap k true)) := by
  apply r.C.out_ext
  intro b
  rw [srcCol, Canvas.prj_stack, Matrix.mul_add]
  have h := r.C.apart_out (by decide : false ≠ true)
  cases b
  · rw [prj_inc_assoc, h.prj_inc_assoc, add_zero]
  · rw [h.symm.prj_inc_assoc, prj_inc_assoc, zero_add]

theorem col_prelude (F : r.Play M) :
    p.col _ F.prelude = ι r.C.src * p.srcCol F.face F.k + ι r.C.tag * p.keyCol F.keys := by
  rw [Run.Play.prelude, map_add, map_add, col_onset, col_onset, srcCol_eq, Matrix.mul_add]
  exact congrArg _ (p.col_block ..)

theorem keys_split (F : r.Play M) : CSplit (p.keyCol F.keys) := by
  obtain ⟨k, hk⟩ := F.pivot
  refine ⟨prj (cell k), ?_⟩
  ext
  rw [prj_cell_mul, keyCol, asCol_apply, Function.comp_apply, hk, map_one]
  rfl

theorem cap_early (k : Fin r.C.m) :
    p.cap k.castSucc false = p.hi false r.b := by
  simp [cap, Run.cut, Challenge.cut]

theorem cap_late :
    p.cap (Fin.last r.C.m) false = p.hi false r.B := by
  simp [cap, Run.cut, Challenge.cut]

theorem cap_zero :
    p.cap 0 false = p.hi false r.b := by
  simp [cap, Run.cut]

set_option backward.isDefEq.respectTransparency.types false in
theorem cap_rank (hr : r.c.rank = true) (k b) :
    p.cap k b = 1 := by
  simp [cap, hr, Run.cut, Challenge.cut, Challenge.b, Challenge.B, hi_zero]

theorem hi_rank (hr : r.c.rank = true) : p.hi false r.b = 1 :=
  p.cap_zero.symm.trans (p.cap_rank hr ..)

theorem cap_power (hr : r.c.rank = false) (k) :
    p.cap k true = 0 := by simp [cap, hr]

end Postal

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
