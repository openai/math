module

public import OAI.NumberTheory.Langlands.Noise.Lattice.Parameters
import OAI.NumberTheory.Langlands.Noise.Steps.Peel

/-!
# Lattice charts

One chart suffices even though noise at different levels uses different
lattices. We use the common larger lattice for partitioning; increments
inside a part are literal. A smaller box (`Box` at factor one) is also the
truncation region used for the noise weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Lattice

open ArithmeticGeometry.Langlands SetTheory.Langlands

open NumberField Module

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Real (exp)
open Cloud

variable {S : Setup E K} {k D n : ℕ}

namespace Params

variable (p : Params S k D n)

structure Box (s : ℝ) (x : S.ring) : Prop where
  mem : x ∈ S.lat p.d
  act : ‖S.act x‖ ≤ s * p.R
  off : ‖S.off x‖ ≤ s * p.U

lemma box_zero {s} (hs : 0 ≤ s) : p.Box s 0 :=
  ⟨(S.lat _).zero_mem, by simpa using mul_nonneg hs p.rp.le,
   by simpa using mul_nonneg hs p.up.le⟩

lemma box_one {x : S.ring} (hm : x ∈ S.lat p.d)
    (ha : ‖S.act x‖ ≤ p.R) (ho : ‖S.off x‖ ≤ p.U) :
    p.Box 1 x :=
  ⟨hm, by rwa [one_mul], by rwa [one_mul]⟩

namespace Box

variable {p} {s t : ℝ} {x y : S.ring}

lemma mono (hx : p.Box s x) (h : s ≤ t) : p.Box t x :=
  ⟨hx.mem, hx.act.trans (mul_le_mul_of_nonneg_right h p.rp.le),
    hx.off.trans (mul_le_mul_of_nonneg_right h p.up.le)⟩

lemma add (hx : p.Box s x) (hy : p.Box t y) : p.Box (s+t) (x+y) := by
  refine ⟨(S.lat _).add_mem hx.mem hy.mem, ?_, ?_⟩ <;> rw [map_add, add_mul]
  · exact (norm_add_le ..).trans (add_le_add hx.act hy.act)
  · exact (norm_add_le ..).trans (add_le_add hx.off hy.off)

lemma neg (hx : p.Box s x) : p.Box s (-x) :=
  ⟨(S.lat _).neg_mem hx.mem, by simpa using hx.act, by simpa using hx.off⟩

lemma sub (hx : p.Box s x) (hy : p.Box t y) : p.Box (s+t) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma eq_zero (hx : p.Box s x) (h : s ≤ p.B^30) (hz : S.red k x = 0) : x = 0 := by
  have hx' := hx.mono h
  apply S.separation p.d_pos
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.b1) (p.b1.trans p.h.r))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.b1) (p.b1.trans p.h.u))
    _ hx'.mem hx'.act hx'.off hz
  have := p.bp
  have := p.up
  apply lt_of_le_of_lt _ p.h.inj
  gcongr
  exact p.d_le

lemma eq (hx : p.Box s x) (hy : p.Box t y) (h : s+t ≤ p.B^30)
    (e : S.red k x = S.red k y) : x = y :=
  sub_eq_zero.mp ((hx.sub hy).eq_zero h (by rw [map_sub, e, sub_self]))

end Box

lemma red_inj {x y} (hx : p.Box 1 x) (hy : p.Box 1 y)
    (e : S.red k x = S.red k y) : x = y :=
  hx.eq hy (by growth [p.h.b]) e

lemma grid_box (i : Fin p.g × Fin p.g) : p.Box 1 (p.rnd.grid i) :=
  p.box_one (p.rnd.grid_mem ..) ((p.rnd.grid_act p.bp i).trans p.h.step)
    ((p.rnd.grid_off i).trans p.h.u)

lemma grid_word_inj :
    Function.Injective (fun i : Fin p.g × Fin p.g ↦ S.red k (p.rnd.grid i)) := fun i j e ↦
  p.rnd.grid_injective p.bp p.g (p.red_inj (p.grid_box i) (p.grid_box j) e)

lemma cell_small {d : ℕ} (hd : 0 < d) (le : (d : ℝ) ≤ p.B^2) :
    (S.Cell d p.T).Finite ∧ (S.Cell d p.T).ncard ≤ p.v := by
  have := p.tp
  obtain ⟨hf, hn⟩ := S.packing hd this.le
  refine ⟨hf, Nat.cast_le (α := ℝ) |>.mp (hn.trans (le_trans ?_ p.h.cell))⟩
  gcongr

end Params

structure Chart (p : Params S k D n) where
  center : Word K k → Word K k
  bad : Set (Word K k)
  pt : Word K k → S.ring
  few : Few p.v center
  bad_le : (bad.ncard : ℝ) ≤ (p.B^4)⁻¹ * Nat.card (Word K k)
  box (x) : p.Box (p.B^10) (pt x)
  red (x) : S.red k (pt x) = x - center x
  stable {x y} : x ∉ bad → p.Box 1 y → center x = center (x + S.red k y)

namespace Params

variable (p : Params S k D n)

private def steps : Steps (Word K k) where
  near i x y := ∃ z : S.ring, p.Box i z ∧ S.red k z = y-x
  refl _ _ := ⟨0, p.box_zero (by positivity), by simp⟩
  symm := by
    rintro _ _ _ ⟨z, hz, e⟩
    exact ⟨-z, hz.neg, by rw [map_neg, e, neg_sub]⟩
  tri := by
    rintro _ _ _ _ _ ⟨z, hz, e⟩ ⟨w, hw, e'⟩
    exact ⟨z+w, by rw [Nat.cast_add]; exact hz.add hw, by rw [map_add, e, e']; abel⟩

lemma chart : Nonempty (Chart p) := by
  let patch x (i : Fin p.g × Fin p.g) := x + S.red k (p.rnd.grid i)
  have near (x) {z} (h : p.Box 1 z) : p.steps.near 1 x (x + S.red k z) :=
    ⟨z, by rwa [Nat.cast_one], by abel⟩
  obtain ⟨f, b, hn, hf, hb, hs⟩ := p.steps.partition (inv_pos.mpr (pow_pos p.bp _))
    p.growth_margin patch
    (fun _ _ _ e ↦ p.grid_word_inj (add_left_cancel e))
    (fun x i ↦ near x (p.grid_box i))
  change ∀ x, ∃ z : S.ring, p.Box ↑(2*p.m) z ∧ S.red k z = x - f x at hn
  choose pt box red using hn
  refine ⟨⟨f, b, pt, ?_, hb, fun x ↦ (box x).mono (by push_cast; exact p.h.mh),
    red, fun hx hy ↦ hs _ hx _ (near _ hy)⟩⟩
  rw [Few.iff_ncard]
  rw [Nat.card_prod, Nat.card_fin, ← sq] at hf
  exact le_of_mul_le_mul_right (hf.trans (by exact_mod_cast p.h.grid)) (pow_pos p.gp _)

end Params

namespace Chart

variable {p : Params S k D n} (c : Chart p)

def gap (x y : Word K k) := c.pt x - c.pt y

lemma red_gap {x y} (h : c.center x = c.center y) :
    S.red k (c.gap x y) = x-y := by rw [gap, map_sub, c.red, c.red, h]; abel

lemma box_gap (x y) : p.Box (p.B^11) (c.gap x y) :=
  ((c.box x).sub (c.box y)).mono (by growth [p.h.b])

lemma identify {x y} (h : c.center x = c.center y)
    {z} (hz : p.Box (p.B^20) z) (e : S.red k z = x-y) :
    c.gap x y = z :=
  (c.box_gap x y).eq hz (by growth [p.h.b]) (by rw [e, c.red_gap h])

lemma increment {x y} (hx : x ∉ c.bad) (hy : p.Box 1 y) :
    c.gap (x + S.red k y) x = y :=
  c.identify (c.stable hx hy).symm (hy.mono (one_le_pow₀ p.b1)) (by abel)

end Chart

/-- A word increment has a lattice lift with controlled active error and inactive size. -/
def Track (S : Setup E K) (d : ℕ) (w : Word K k) (z : ℂ) (a b : ℝ) : Prop :=
  ∃ x : S.ring, S.red k x = w ∧ x ∈ S.lat d ∧ ‖S.act x - z‖ ≤ a ∧ ‖S.off x‖ ≤ b

namespace Track

variable {d : ℕ} {w w' : Word K k} {z z' : ℂ} {a a' b b' : ℝ}

lemma zero : Track S d (0 : Word K k) 0 0 0 :=
  ⟨0, by simp⟩

lemma weaken (h : Track S d w z a b) (ha : a ≤ a') (hb : b ≤ b') :
    Track S d w z a' b' := by
  obtain ⟨x, rfl, hx, ha', hb'⟩ := h
  exact ⟨x, rfl, hx, ha'.trans ha, hb'.trans hb⟩

lemma congr (h : Track S d w z a b) (hw : w = w') (hz : z = z')
    (ha : a ≤ a') (hb : b ≤ b') : Track S d w' z' a' b' :=
  hw ▸ hz ▸ h.weaken ha hb

lemma shift (h : Track S d w z a b) {c} (hz : ‖z-z'‖ ≤ c) : Track S d w z' (a+c) b := by
  obtain ⟨x, rfl, hx, ha, hb⟩ := h
  exact ⟨x, rfl, hx, (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add ha hz), hb⟩

lemma neg (h : Track S d w z a b) : Track S d (-w) (-z) a b := by
  obtain ⟨x, rfl, hx, ha, hb⟩ := h
  refine ⟨-x, map_neg .., (S.lat _).neg_mem hx, ?_, by simpa using hb⟩
  rw [map_neg, neg_sub_neg, norm_sub_rev]
  exact ha

lemma add (h : Track S d w z a b) (h' : Track S d w' z' a' b') :
    Track S d (w+w') (z+z') (a+a') (b+b') := by
  obtain ⟨x, rfl, hx, ha, hb⟩ := h
  obtain ⟨y, rfl, hy, ha', hb'⟩ := h'
  refine ⟨x+y, map_add .., (S.lat _).add_mem hx hy, ?_, ?_⟩
  · rw [map_add, add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add ha ha')
  · rw [map_add]
    exact (norm_add_le ..).trans (add_le_add hb hb')

lemma sub (h : Track S d w z a b) (h' : Track S d w' z' a' b') :
    Track S d (w-w') (z-z') (a+a') (b+b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

lemma sum {ι : Type} {w : ι → Word K k} {z : ι → ℂ}
    (h : ∀ i, Track S d (w i) (z i) a b) (s : Finset ι) :
    Track S d (∑ i ∈ s, w i) (∑ i ∈ s, z i) (s.card * a) (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (S := S) (d := d) (k := k))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_comm _ (1:ℝ), add_mul, add_mul, one_mul, one_mul]
    exact (h i).add ih

end Track

namespace Params

variable (p : Params S k D n)

/-- Small lists from labels plus track control inside each label class. -/
lemma few {X L : Type} {d : ℕ} (hd : 0 < d) (le : (d : ℝ) ≤ p.B^2)
    {f : X → Word K k} {g : X → L} (hg : Few (p.v^3) g)
    (h : ∀ x y, g x = g y → Track S d (f x - f y) 0 p.T p.T) :
    Few (listSize k) f := by
  choose rep hr using fun z : Set.range g ↦ z.property
  let a (x : X) := rep ⟨g x, x, rfl⟩
  choose lift red mem act off using fun x ↦ h x (a x) (hr ⟨g x, x, rfl⟩).symm
  obtain ⟨hc, hc'⟩ := p.cell_small hd le
  have hf : Few p.v lift := by
    apply Few.of_subset (S := S.Cell d p.T)
    · exact fun x ↦ ⟨mem x, S.house_le (by simpa using act x) (off x)⟩
    · rw [← hc.cast_ncard_eq]
      exact_mod_cast hc'
  refine Few.weaken ((hg.pair hf).of_ker ?_) (by simpa [pow_succ] using p.lists)
  intro x y e
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  have hr' : a x = a y := congrArg rep (Subtype.ext e)
  have := congrArg (S.red k) e'
  rwa [red, red, hr', sub_left_inj] at this

end Params

end OAI.NumberTheory.Langlands.Noise.Lattice
