module

public import OAI.NumberTheory.ShaFiniteness.Tape.Section
public import OAI.NumberTheory.ShaFiniteness.Arch.Tiles
public import OAI.NumberTheory.ShaFiniteness.Arch.Stripe
public import OAI.NumberTheory.ShaFiniteness.Arch.Ticket

/-!
# Painting on stripes

Each tick is a color cell, each stripe has width w.
After compressing tickets to stripe diagonals, products are exact
and ticket choices give the same operator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open Stage Obj Paint

variable {D : Script} {S : Square D}

structure Canvas (t : Tape S) (n : ℕ) (w : ℝ) where
  q : Nat.Primes
  wide : 0 < w
  many : 0 < n
  palette : t.Color q (w / n) (4*n)

lemma Canvas.nonempty (t : Tape S) [t.Colors] {w n} (hw : 0 < w) (hn : 0 < n) :
    Nonempty (Canvas t n w) :=
  ⟨⟨⟨2,Nat.prime_two⟩, hw, hn,
    (t.exists_color _ (by positivity) (by positivity)).some⟩⟩

namespace Canvas

variable {n : ℕ} {w : ℝ} {t : Tape S} (c : Canvas t n w)
    {i j : Stripe n} {f g : D.R}

/-- Width of p ticks. -/
def span (_c : Canvas t n w) (p : ℕ) := p * (w / n)

@[simp] lemma span_zero : c.span 0 = 0 := by simp [span]

lemma span_nonneg (p) : 0 ≤ c.span p := by
  have := c.wide; unfold span; positivity

lemma span_add (p r) : c.span (p+r) = c.span p + c.span r := by simp [span,add_mul]

@[simp] lemma span_full : c.span n = w :=
  mul_div_cancel₀ _ (by exact_mod_cast c.many.ne')

lemma span_le {p} (hp : p ≤ n) : c.span p ≤ w := by
  apply le_trans _ c.span_full.le
  have := c.wide; unfold span; gcongr

def tiles : Tiles t.Reg (Stripe n) where
  e := c.palette.proj
  ortho := ⟨fun i => by simp [c.palette.ortho], fun h => by simp [c.palette.ortho,h]⟩
  sum_one := c.palette.sum

def compress := c.tiles.keep (fun i j => i.stripe = j.stripe)

lemma speed {p} (hf : f.Good D.n) (hc : f.cost D.n ≤ c.span p)
    (h : c.tiles.cell (t.act f) i j ≠ 0) :
    ∃ a ≤ p, j.walk a = i := by
  by_contra! hn
  exact h (c.palette.speed hf hc j i fun a ha e => hn a ha (Fin.ext e.symm))

variable [t.Register]

lemma shift (i : Stripe n) (p) :
    t.act (D.pow c.q (c.span p)) * c.tiles.e i =
      c.tiles.e (i.walk p) * t.act (D.pow c.q (c.span p)) := by
  induction p with
  | zero => rw [Stripe.walk_zero, span_zero, D.pow_zero, t.act_one, one_mul,mul_one]
  | succ p ih =>
    have e :
        t.act (D.pow c.q (c.span 1)) * c.tiles.e (i.walk p) =
          c.tiles.e (i.walk (p+1)) * t.act (D.pow c.q (c.span 1)) := by
      rw [Stripe.walk_add, show c.span 1 = w/n by simp [span]]
      exact c.palette.shift _ _ rfl
    rw [c.span_add, add_comm (c.span p), D.pow_add, t.act_mul (D.rat_pow ..) (D.rat_pow ..),
      mul_assoc, ih, ← mul_assoc, e, mul_assoc]

lemma shift_ne (hf : f.Rat D.n) (p) (h : c.tiles.cell (t.act f) i j ≠ 0) :
    c.tiles.cell (t.act (D.pow c.q (c.span p) * f)) (i.walk p) j ≠ 0 := by
  rw [Tiles.cell, t.act_mul (D.rat_pow ..) hf, ← mul_assoc, ← c.shift,
    mul_assoc _ _ (t.act f), mul_assoc]
  intro he
  apply h
  have hi := (t.act_scalar_bijective (D.rat_pow c.q (c.span p))
    (D.scalar_pow ..) (D.pow_ne_zero _ _)).1
  ext x
  apply hi
  rw [Tiles.cell, ← Hom.mul_apply,he,Hom.zero_apply,map_zero]

lemma recedes {p k} (hk : k ≤ p) (hf : f.Rat D.n)
    (hg : (D.pow c.q (c.span p) * f).Good D.n)
    (hc : (D.pow c.q (c.span p) * f).cost D.n ≤ c.span k)
    (h : c.tiles.cell (t.act f) i j ≠ 0) :
    ∃ d, p-k ≤ d ∧ d ≤ p ∧ i.walk d = j := by
  obtain ⟨a,ha,e⟩ := c.speed hg hc (c.shift_ne hf p h)
  refine ⟨p-a, by omega, by omega, Stripe.walk_cancel (d := a) ?_⟩
  rw [← Stripe.walk_add,Nat.sub_add_cancel (ha.trans hk), e]

variable {M N : Paint D}

lemma recedes_ticket (hf : Ticket M c.q w w f)
    (h : c.tiles.cell (t.act f) i j ≠ 0) : ∃ d ≤ n, i.walk d = j := by
  obtain ⟨d,_,hd,e⟩ := c.recedes (le_refl n) hf.rat (by rw [span_full]; exact hf.cost.1)
    (by rw [span_full]; exact hf.cost.2) h
  exact ⟨_,hd,e⟩

lemma compress_zero (hf : Ticket 0 c.q w (w+w) f) : c.compress (t.act f) = 0 := by
  refine c.tiles.keep_eq_zero fun i j h hs => ?_
  obtain ⟨d,hlo,hhi,e⟩ := c.recedes (show n ≤ n+n by omega) hf.rat
    (by rw [span_add,span_full]; exact hf.cost.1)
    (by rw [span_add,span_full]; simpa using hf.cost_of_zero (by linarith [c.wide])) h
  have := Stripe.nowrap e (by omega) hs
  omega

lemma compress_eq (hf : Ticket M c.q w (w+w) f) (hg : Ticket M c.q w (w+w) g) :
    c.compress (t.act f) = c.compress (t.act g) := by
  have hz := hf.sub hg
  rw [sub_self] at hz
  rw [compress, ← sub_eq_zero, ← Tiles.keep_sub, ← t.act_sub hf.rat hg.rat]
  exact c.compress_zero hz

lemma compress_mul (hf : Ticket M c.q w w f) (hg : Ticket N c.q w w g) :
    c.compress (t.act (f*g)) = c.compress (t.act f) * c.compress (t.act g) := by
  rw [t.act_mul hf.rat hg.rat]
  refine c.tiles.keep_mul fun i j k h h' => ?_
  obtain ⟨_,hd,e⟩ := c.recedes_ticket hf h
  obtain ⟨_,hd',e'⟩ := c.recedes_ticket hg h'
  exact Stripe.together hd hd' e e'

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
