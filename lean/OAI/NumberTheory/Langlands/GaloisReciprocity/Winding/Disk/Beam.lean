module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Rotor
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Packets needed at one band and rotor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticIntersections Mixed Price

variable {p : Nat.Primes} {K : GField} {b : ℝ}

/-- A label-stamp translated by the period. -/
def pennon (p : Nat.Primes) (J : FBand b) (k : ℤ) (i : K.G) (a : ℝ) :=
  leg (J.lo + k * logPrime p) J.len i a

structure Fits (p : Nat.Primes) (K : GField) (w : ℝ) (J : FBand b) (c : ℝ) : Prop where
  pos : 0 < c
  short : J.len ≤ logPrime p
  slack : 2*c * (J.len / K.d) < w

variable {R : Arith} [R.Coherent] {X : R.Bundle}
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {o : Z}

variable (Q : Prism X.Cut o) (P : Profile K.G → X.Cut)

/-- Specialization of a literal ramp, through half its height. -/
def Blade (p : Nat.Primes) (J : FBand b) (c : ℝ) (k : ℤ) (i : K.G) (t : ℝ) (z : Z) : Prop :=
  ∃ F : Score2 X.Cut, Q.Sends F.toScore z ∧ F.toScore ≤ 0 ∧
    ∀ a, 0 ≤ a → a ≤ c →
      F.toScore.ge (-(t * (J.lower * a))) = P (pennon p J k i a)

structure Beam (C : Crown p K.G) (I : Ink p Z)
    (J : FBand b) (c d : ℝ) (f : Fan p) (j : ℕ → K.G)
    (r : K.G → ℝ → Z) (g : AinfC p → ℝ → Z) : Prop extends Roll C I o r g where
  blade (i t) : 0 < t → Blade Q P p J c 0 i t (r i t)
  hinge {y} : IsRoot y → Hinge (volts J d c) (cash K J d c) (fun t => g y (d*t))
  tip (n t) : 0 < t → Blade Q P p J c (period n) (j n) t (g (f.tip n) t)

variable {Q P}

variable {J : FBand b} {c d : ℝ} {f : Fan p} {j : ℕ → K.G} {C : Crown p K.G}
    {I : Ink p Z} {r : K.G → ℝ → Z} {g : AinfC p → ℝ → Z}

lemma Beam.fronts (h : Beam Q P C I J c d f j r g) : Fronts X Q P J c r := by
  intro i t ht
  obtain ⟨F,hF,h0,he⟩ := h.blade i t ht
  refine ⟨F,hF.send_eq,h0,fun a ha hac => ?_⟩
  rw [he a ha hac]
  simp [pennon,leg,FBand.len,stamp]

lemma Blade.le_strip {k i t z} (h : Blade Q P p J c k i t z) {a D : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (e : D = t * (J.lower * a)) :
    shift z D ≤ Q.strip 0 D (P (pennon p J k i a)) := by
  obtain ⟨F,hF,h0,he⟩ := h
  rw [←he a ha hac,←e]
  suffices z ≤ Q.strip (-D) 0 (F.toScore.ge (-D)) by
    simpa [Q.shift_strip] using shift_mono this (le_refl D)
  apply le_sup_left.trans
  refine (hF (-D)).2 ?_
  rintro _ ⟨s,rfl⟩
  dsimp only
  rcases le_total s (-D) with hs|hs
  · rw [Q.strip_le_case hs]; exact Q.le_strip ..
  rcases le_or_gt s 0 with ht|ht
  · exact (Q.strip_mono _ _ (F.toScore.ge_antitone hs)).trans (Q.strip_mono_right _ ht _)
  have hbot : F.toScore.ge s = ⊥ := by
    apply le_bot_iff.mp
    apply (h0 s).trans
    change (Score.constant _).ge s ≤ _
    rw [Score.ge_constant, ite_eq_right ht.not_ge]
  rw [hbot,Q.strip_bot]
  exact Q.le_strip ..

lemma volts_pos (J : FBand b) (hd : 0 < d) (hc : 0 < c) : 0 < volts J d c :=
  mul_pos hd (mul_pos J.lower_pos (by positivity))

lemma cash_pos (K : GField) (J : FBand b) (hd : 0 < d) (hc : 0 < c) : 0 < cash K J d c := by
  rw [cash_eq]
  exact mul_pos (by positivity) (div_pos (tile_pos J) (Nat.cast_pos.mpr Nat.card_pos))

lemma mesh_fits (p : Nat.Primes) (K : GField) (A : FBand b) {w δ : ℝ}
    (hw : 0 < w) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ J in mesh A, Fits p K w J c ∧ Real.exp J.len ≤ 1+δ := by
  have h := mesh_len A
  have ht := (h.div_const (K.d:ℝ)).const_mul (2*c)
  have hx := (Real.continuous_exp.tendsto 0).comp h
  rw [zero_div,mul_zero] at ht
  rw [Real.exp_zero] at hx
  filter_upwards [h.eventually (gt_mem_nhds (logPrime_pos p)), ht.eventually (gt_mem_nhds hw),
    hx.eventually (gt_mem_nhds (show (1:ℝ) < 1+δ by linarith))]
    with J hl ht hx
  exact ⟨⟨hc,le_of_lt hl,ht⟩,le_of_lt hx⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
