module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Spin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Tip

/-!
# Shift monotonicity

Work in the geometry up to negligible errors ("ink"). A detached
flag has zero pairing there with every tame flag on a fresh factor.
We need a stronger statement with shifts and additions. We derive
the one-sided sign under shifts by optimizing over arbitrary fresh
alphabet and perturbing with the detached flag. This replaces the
explicit many-copy norm expansion of G17c with a local argument.
Then follow G17c via the rotation inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands

open Logic.Langlands.Pulse Port


variable [Scope] [Clock]
  {R : ∀ [Tick], Rack}
  {A B V : ∀ [Tick], Alphabet}

variable {x : ∀ [Tick], R.Flag A} {y : ∀ [Tick], R.Flag V} {z : ∀ [Tick], R.Flag B}

def trace (y : ∀ [Tick], R.Flag V) (s : ∀ [Tick], Shift V A)
    (x : ∀ [Tick], R.Flag A) : HR :=
  ink (test y s x)

lemma trace_eq (s : ∀ [Tick], Shift V A) :
    trace y s x = dot (R.run (spin s) x) (R.run (.left V A) y) := rfl

structure Detached (x : ∀ [Tick], R.Flag A) : Prop where
  tame : Tame x
  zero {V : ∀ [Tick], Alphabet} {y : ∀ [Tick], R.Flag V} (hy : Tame y) :
    trace y 1 x = 0

lemma tame_run (p : ∀ [Tick], Port A B) :
    Tame (R.run p x) ↔ Tame x := by
  rw [tame_dot, tame_dot, dot_run]

lemma trace_congr {x' : ∀ [Tick], R.Flag A} (e : Hazy x x')
    (hy : Tame y) (s : ∀ [Tick], Shift V A) :
    trace y s x = trace y s x' :=
  (e.run (spin s)).gsubst_dot (hy.run _)

lemma trace_run (y : ∀ [Tick], R.Flag V)
    (p : ∀ [Tick], Port A B) (s : ∀ [Tick], Shift V A) (t : ∀ [Tick], Shift V B)
    (e : Often (∀ v, Coasts p (s v) (t v))) (x : ∀ [Tick], R.Flag A) :
    trace y t (R.run p x) = trace y s x := by
  apply ink_congr; pulse [e] with e; exact test_run _ _ _ _ e _

lemma detached_run (p : ∀ [Tick], Port A B) :
    Detached (R.run p x) ↔ Detached x := by
  constructor
  · intro d
    refine ⟨(tame_run p).mp d.tame, ?_⟩
    intro V y h
    rw [← trace_run _ p 1 1, d.zero h]
    pulse; intro; exact Coasts.one _
  · intro d
    refine ⟨d.tame.run p, ?_⟩
    intro V y h
    rw [trace_run _ p 1 1, d.zero h]
    pulse; intro; exact Coasts.one _

lemma Detached.run (d : Detached x) (p : ∀ [Tick], Port A B) :
    Detached (R.run p x) := (detached_run p).mpr d

lemma Detached.congr {x' : ∀ [Tick], R.Flag A} (d : Detached x) (e : Hazy x x') :
    Detached x' :=
  ⟨e.symm.tame d.tame, fun h => (trace_congr e.symm h _).trans (d.zero h)⟩

lemma Detached.apart (d : Detached x) (hz : Tame z)
    {p : ∀ [Tick], Port A V} {q : ∀ [Tick], Port B V}
    (e : Often (p.Apart q)) :
    dot (R.run p x) (R.run q z) = 0 := by
  rw [← d.zero hz]
  apply ink_congr; pulse [e] with h; exact (test_one_apart h.symm _ _).symm

lemma Detached.lr (d : Detached x) (hz : Tame z) :
    dot (R.run (.left A B) x) (R.run (.right A B) z) = 0 :=
  d.apart hz (by pulse; exact Port.apart _ _)

lemma trace_stack (y : ∀ [Tick], R.Flag V)
    (s : ∀ [Tick], Shift V A) (t : ∀ [Tick], Shift V B)
    (x : ∀ [Tick], R.Flag A) (z : ∀ [Tick], R.Flag B) :
    trace y s x + trace y t z ≤ trace y (both s t) (stack x z) := by
  rw [trace, trace, ← ink_add]; apply ink_le; pulse; exact test_stack ..

private def loss (y : ∀ [Tick], R.Flag V)
    (s : ∀ [Tick], Shift V A) (x : ∀ [Tick], R.Flag A) : HR :=
  gap2 (R.run (spin s) x) (R.run (.left V A) y)

private lemma loss_eq (s : ∀ [Tick], Shift V A) (x : ∀ [Tick], R.Flag A) :
    loss y s x = dot x x + dot y y - 2 * trace y s x := by
  rw [loss, gap2_eq, dot_run, dot_run]; rfl

private lemma optimal (hy : Tame y) :
    ∃ B : ∀ [Tick], Alphabet, ∃ t : ∀ [Tick], Shift V B,
    ∃ z : ∀ [Tick], R.Flag B, Tame z ∧
      ∀ {A : ∀ [Tick], Alphabet} (s : ∀ [Tick], Shift V A)
        (x : ∀ [Tick], R.Flag A), loss y t z ≤ loss y s x := by
  let D : ∀ [Tick], Type 1 := (B : Alphabet) × Shift V B × R.Flag B
  have : ∀ [Tick], Nonempty D := ⟨⟨V,1,y⟩⟩
  let f : ∀ [Tick], D → ℝ := fun ⟨B,t,z⟩ =>
    -(dist (R.run (spin t) z) (R.run (.left V B) y) ^ 2)
  obtain ⟨d,hd⟩ := glim_near_max (f := f) (cap := 0) (eps := grep rate⁻¹)
    (fun d => by pulse; exact neg_nonpos.mpr (sq_nonneg _))
    (by rw [glim_grep]; exact inv_pos.mpr rich.pos)
  let B : ∀ [Tick], Alphabet := d.1
  let t : ∀ [Tick], Shift V B := d.2.1
  let z : ∀ [Tick], R.Flag B := d.2.2
  have opt {A : ∀ [Tick], Alphabet} (s : ∀ [Tick], Shift V A)
      (x : ∀ [Tick], R.Flag A) : loss y t z ≤ loss y s x := by
    have r : ink (grep rate⁻¹) = 0 := by rw [ink, glim_grep, ink_rateInv]
    rw [← neg_le_neg_iff, loss, loss, gap2, gap2, ← ink_neg, ← ink_neg,
      ← add_zero (ink (- (dist (R.run (spin t) z) (R.run (.left V B) y) ^ 2))),
      ← r, ← ink_add]
    apply ink_le; pulse [hd] with h; exact h ⟨A,s,x⟩
  refine ⟨B,t,z,(tame_run (spin t)).mp ?_,@opt⟩
  have testz := opt (A := V) 1 y
  have hm := ((hy.run (spin (1 : Shift V V))).mgap (hy.run (.left V V)))
  refine (hy.run (.left V B)).near ?_
  exact hm.of_le (gap_nonneg _ _) (gap_le_of_sq testz)

private lemma gdil (p : ∀ [Tick], Port A B) (hx : Tame x) (hz : Tame z)
    {r : ∀ [Tick], ℝ} (hr : Often (0 ≤ r ∧ r ≤ 1)) :
    dot (R.run p (dilate r x)) z = ink r * dot (R.run p x) z := by
  rw [← part_dot (hx.run p) hz hr]
  apply ink_congr; pulse; rw [run_dilate]

/-- One-sided disposal after arbitrary shift. -/
lemma Detached.dispose (d : Detached x) (hy : Tame y) (s : ∀ [Tick], Shift V A) :
    trace y s x ≤ 0 := by
  obtain ⟨B,t,z,hz,opt⟩ := optimal hy
  refine tip ((d.tame.run (spin s)).mdot (hy.run (.left V A))) (d.tame.mdot d.tame) ?_
  intro r hr
  change 2 * ink r * trace y s x ≤ ink r * (ink r * dot x x)
  have h := opt (both s t) (stack (dilate r x) z)
  rw [loss_eq,loss_eq] at h
  have k := trace_stack y s t (dilate r x) z
  have e : trace y s (dilate r x) = ink r * trace y s x :=
    gdil (spin s) d.tame (hy.run _) hr
  rw [e] at k
  unfold stack at h k
  rw [dot_plus, dot_run, dot_run,
    gdil _ d.tame (hz.run _) hr, d.lr hz,
    part_dot d.tame (part_tame d.tame hr) hr, dot_comm x (dilate r x),
    part_dot d.tame d.tame hr] at h
  linarith only [h, k]

/-- Removing a fresh summand. -/
lemma Detached.remove (d : Detached x) (hz : Tame z) (hy : Tame y)
    (s : ∀ [Tick], Shift V A) (t : ∀ [Tick], Shift V B) :
    trace y (both s t) (stack x z) ≤ trace y t z := by
  rw [← trace_run y (.right A B) t (both s t) (by pulse; exact both_right s t)]
  let P : ∀ [Tick], Port (A.prod B) (V.prod (A.prod B)) := spin (both s t)
  let a : ∀ [Tick], R.Flag (A.prod B) := R.run (.left A B) x
  let b : ∀ [Tick], R.Flag (A.prod B) := R.run (.right A B) z
  let u : ∀ [Tick], R.Flag (V.prod (A.prod B)) := R.run (.left V _) y
  change dot (R.run P (a+b)) u ≤ dot (R.run P b) u
  have e : dot (R.run P (a+b)) u = dot (R.run P a + R.run P b) u := by
    apply ink_congr; pulse; rw [Rack.run_add]
  rw [e, ← zero_add (dot (R.run P b) u), ← ink_zero]
  have ha : Tame a := d.tame.run _
  have hb : Tame b := hz.run _
  have hu : Tame u := hy.run _
  refine tilt (ha.run P) (hb.run P) hu (by rw [ink_zero]; exact moderate_zero) ?_
  intro r hr
  have e : dot a b = 0 := d.lr hz
  rw [dot_run, dot_comm b a, e, ink_zero, mul_zero, add_zero, dot_comm]
  let w : ∀ [Tick], R.Flag (V.prod B) :=
    R.run (spin t) z + dilate r (R.run (.left V B) y)
  have hw : Tame w := (hz.run _).plus (part_tame (hy.run _) hr)
  refine Eq.trans_le ?_ (d.dispose hw (fun v => s v.1))
  apply ink_congr; pulse; exact (test_expand y s t x z r).symm

lemma Detached.combine (d : Detached x) (hz : Tame z) (hy : Tame y)
    (s : ∀ [Tick], Shift V A) (t : ∀ [Tick], Shift V B)
    {C : ∀ [Tick], Alphabet} (g : ∀ [Tick], Shift V C)
    {p : ∀ [Tick], Port A C} {q : ∀ [Tick], Port B C}
    (ap : Often (p.Apart q))
    (hp : Often (∀ v, Coasts p (s v) (g v)))
    (hq : Often (∀ v, Coasts q (t v) (g v))) :
    trace y g (R.run p x + R.run q z) ≤ trace y t z := by
  refine Eq.trans_le ?_ (d.remove hz hy s t)
  apply ink_congr
  pulse [ap,hp,hq] with a b c
  exact test_combine _ _ _ _ a b c _ _

/-- Shift monotonicity by a shear sending a single shift to both. -/
lemma shift_le (d : Detached x) (dz : Detached z) (hy : Tame y)
    (s : ∀ [Tick], Shift V A) (t : ∀ [Tick], Shift V B)
    (g : ∀ [Tick], Perm (A.prod B))
    (comm : Often (∀ v a, g (both s 1 v a) = both s t v (g a)))
    (fixed : Hazy (stack x z) (rename g (stack x z))) :
    trace y s x ≤ trace y t z := by
  refine le_trans ?_ (d.remove dz.tame hy s t)
  have lo := trace_stack y s 1 x z
  rw [dz.zero hy, add_zero, trace_congr fixed hy] at lo
  refine lo.trans_eq ?_
  apply ink_congr
  pulse [comm] with h
  exact test_rename _ _ _ _ h _

/-- Reorder two sums before stacking. -/
lemma stack_add_hazy {a b : ∀ [Tick], R.Flag A} {c d : ∀ [Tick], R.Flag B}
    (ha : Detached a) (hb : Detached b) (hs : Detached (a+b))
    (hc : Tame c) (hd : Tame d) :
    Hazy (stack (a+b) (c+d)) (stack a c + stack b d) := by
  refine Hazy.trans ?_ (regroup (ha.tame.run (.left A B)) (hb.tame.run _)
    (hc.run (.right A B)) (hd.run _) ?_)
  · apply hazy_of_eq; pulse; simp [stack]
  rw [ha.lr hc,hb.lr hc,ha.lr hd,hb.lr hd,add_zero,add_zero,dot_comm]
  refine le_of_eq (Eq.trans ?_ (hs.lr (hc.plus hd)))
  apply ink_congr; pulse; simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
