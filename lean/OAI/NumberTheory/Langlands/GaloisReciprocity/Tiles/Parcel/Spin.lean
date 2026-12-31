module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PackKit
public import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Geometry of externally controlled shifts

`test v s x`: pairing a flag after a shift with a flag on the
control factor. Compatibility with replication, product shifts,
and renamings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Port


variable {A B V : Alphabet} {R : Rack}

abbrev Perm (A : Alphabet) := Equiv.Perm A
abbrev Shift (V A : Alphabet) := V → Perm A

/-- Fresh port with shift. -/
def spin (s : Shift V A) : Port A (V.prod A) :=
  (right V A).trans (pull (steer s))

lemma spin_one : spin (1 : Shift V A) = right V A := rfl

@[simp] lemma spin_get (s : Shift V A) (z) :
    (spin s).get z = s z.1 z.2 := rfl

@[simp] lemma spin_put (s : Shift V A) (z) (a : A) :
    (spin s).put z a = (z.1,(s z.1).symm a) := rfl

/-- Paired readout under a shift. -/
def test (y : R.Flag V) (s : Shift V A) (x : R.Flag A) : ℝ :=
  pairing (R.run (spin s) x) (R.run (.left V A) y)

lemma norm_run (p : Port A B) (x : R.Flag A) : dist (R.run p x) 0 = dist x 0 := by
  simpa only [R.run_zero] using R.dist_run p x 0

lemma pairing_run (p : Port A B) (x z : R.Flag A) :
    pairing (R.run p x) (R.run p z) = pairing x z := by
  unfold pairing
  rw [norm_run, norm_run, R.dist_run]

lemma run_dilate (p : Port A B) (x : R.Flag A) (t : ℝ) :
    R.run p (dilate t x) = dilate t (R.run p x) := by
  rw [Score2.dilate_eq, Score2.dilate_eq, Rack.run_scale]

lemma test_dilate (y : R.Flag V) (s : Shift V A) (x : R.Flag A) {t : ℝ}
    (ht : 0 ≤ t) : test y s (dilate t x) = t * test y s x := by
  rw [test, test, run_dilate, pairing_dilate _ _ ht]

lemma test_super (y : R.Flag V) (s : Shift V A) (x x' : R.Flag A) :
    test y s x + test y s x' ≤ test y s (x+x') := by
  unfold test
  rw [R.run_add, ← Score2.coneAdd_eq]; exact pairing_coneAdd_ge ..

lemma test_lip (y : R.Flag V) (s : Shift V A) (x x' : R.Flag A) :
    |test y s x - test y s x'| ≤ dist x x' * dist y 0 :=
  (abs_pairing_sub_le _ _ _).trans_eq (by rw [Rack.dist_run, norm_run])

lemma test_embed (y : R.Flag V) (s : Shift V A) (x : R.Flag A) (p : Port (V.prod A) B) :
    test y s x = pairing (R.run ((spin s).trans p) x)
      (R.run ((left V A).trans p) y) := by
  rw [R.run_trans, R.run_trans, pairing_run]; rfl

/-- A port equivariant for two actions. -/
def Coasts (p : Port A B) (g : Perm A) (h : Perm B) : Prop :=
  ∀ b a, h (p.put b a) = p.put (h b) (g a)

namespace Coasts

variable {p : Port A B} {g : Perm A} {h : Perm B}

lemma one (p : Port A B) : Coasts p 1 1 := fun _ _ => rfl

lemma get (e : Coasts p g h) (b : B) : p.get (h b) = g (p.get b) := by
  conv => lhs; rw [← p.put_get b, e, get_put]

lemma trans {q : Port B V} {k : Perm V}
    (e : Coasts p g h) (d : Coasts q h k) : Coasts (p.trans q) g k := by
  intro b a; rw [put_trans, put_trans, d, e, d.get]

lemma pullback (e : Coasts p g h) :
    p.trans (pull h) = (pull g).trans p := by
  refine Port.ext (fun b a => ?_)
  change h.symm (p.put (h b) a) = p.put b (g.symm a)
  apply h.injective; rw [e]; simp

lemma renamed (e : Coasts p g h) (x : R.Flag A) :
    rename h (R.run p x) = R.run p (rename g x) := by
  rw [rename, ← Rack.run_trans, e.pullback, Rack.run_trans]; rfl

lemma fixed (e : Coasts p 1 h) (x : R.Flag A) :
    rename h (R.run p x) = R.run p x := by
  rw [e.renamed, rename]
  exact congrArg _ (R.run_refl x)

end Coasts

lemma spin_extend (p : Port A B) (s : Shift V A) (t : Shift V B)
    (e : ∀ v, Coasts p (s v) (t v)) :
    (spin s).trans ((Port.refl V).prod p) = p.trans (spin t) := by
  refine Port.ext (fun z a => Prod.ext rfl ?_)
  change p.put z.2 ((s z.1).symm a) = (t z.1).symm (p.put (t z.1 z.2) a)
  apply (t z.1).injective
  rw [e z.1]; simp

lemma test_run (y : R.Flag V) (p : Port A B) (s : Shift V A) (t : Shift V B)
    (e : ∀ v, Coasts p (s v) (t v)) (x : R.Flag A) :
    test y t (R.run p x) = test y s x := by
  rw [test_embed y s x ((Port.refl V).prod p), spin_extend p s t e,
      left_prod, refl_trans, R.run_trans]; rfl

def both (s : Shift V A) (t : Shift V B) : Shift V (A.prod B) :=
  fun v => Equiv.prodCongr (s v) (t v)

lemma both_left (s : Shift V A) (t : Shift V B) (v) :
    Coasts (left A B) (s v) (both s t v) := fun _ _ => rfl

lemma both_right (s : Shift V A) (t : Shift V B) (v) :
    Coasts (right A B) (t v) (both s t v) := fun _ _ => rfl

lemma test_stack (y : R.Flag V) (s : Shift V A) (t : Shift V B)
    (a : R.Flag A) (b : R.Flag B) :
    test y s a + test y t b ≤ test y (both s t) (stack a b) := by
  rw [← test_run y _ _ _ (both_left s t), ← test_run y _ _ _ (both_right s t)]
  exact test_super ..

lemma test_rename (y : R.Flag V) (s t : Shift V A) (g : Perm A)
    (h : ∀ v a, g (s v a) = t v (g a)) (x : R.Flag A) :
    test y s (rename g x) = test y t x := by
  refine test_run y (pull g) t s ?_ x
  intro v a b; change s v (g.symm b) = g.symm (t v b)
  apply g.injective; rw [h]; simp

lemma test_one_apart {p : Port A V} {q : Port B V} (h : q.Apart p)
    (x : R.Flag A) (y : R.Flag B) :
    test y 1 x = pairing (R.run p x) (R.run q y) := by
  rw [test_embed _ _ _ h.pair, spin_one, h.left_pair, h.right_pair]

lemma test_combine {C : Alphabet} (y : R.Flag V)
    (s : Shift V A) (t : Shift V B) (s' : Shift V C)
    {p : Port A C} {q : Port B C} (h : p.Apart q)
    (hp : ∀ v, Coasts p (s v) (s' v))
    (hq : ∀ v, Coasts q (t v) (s' v))
    (a : R.Flag A) (b : R.Flag B) :
    test y s' (R.run p a + R.run q b) =
      test y (both s t) (stack a b) := by
  have hor (v) : Coasts h.pair (both s t v) (s' v) := by
    intro c w
    rw [h.put_pair, h.put_pair, hp, hq]; rfl
  rw [← test_run y _ _ _ hor, stack, R.run_add, ← R.run_trans, ← R.run_trans,
    h.left_pair, h.right_pair]

/-- Expand a test with an extra steered fresh flag on the control space. -/
lemma test_expand (y : R.Flag V) (s : Shift V A) (t : Shift V B)
    (a : R.Flag A) (b : R.Flag B) (r : ℝ) :
    test (R.run (spin t) b + dilate r (R.run (.left V B) y))
      (fun z => s z.1) a =
    pairing (R.run (spin (both s t)) (R.run (.left A B) a))
      (R.run (spin (both s t)) (R.run (.right A B) b) +
        dilate r (R.run (.left V _) y)) := by
  let p : Port ((V.prod B).prod A) (V.prod (A.prod B)) := {
    get := fun (v,a,b) => ((v,b),a)
    put := fun _ ((v,b),a) => (v,a,b)
    get_put := fun _ _ => rfl
    put_get := fun _ => rfl
    put_put := fun _ _ _ => rfl }
  rw [test_embed _ _ _ p, R.run_add, run_dilate, ← R.run_trans, ← R.run_trans,
      ← R.run_trans, ← R.run_trans, ← spin_extend _ _ _ (both_left s t),
      ← spin_extend _ _ _ (both_right s t)]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
