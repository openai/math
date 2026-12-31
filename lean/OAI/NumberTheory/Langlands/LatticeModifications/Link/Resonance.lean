module

public import OAI.NumberTheory.Langlands.LatticeModifications.Idioms
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till

/-!
# Resonances

We descend bills per sounding, including the one for padding and those
for all three height offers for every Knot. This file gives a
semiring criterion for all the bills to be regular: one only needs
the *combination* of the tangential offer and vertex bias to be
regular, in addition to the clamped depth readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open Insertion Wall.Till

variable {Z J C A I : Type*} [Fintype A]

namespace Dialect

structure Cashy (P : Dialect J C A I) : Prop where
  a : Cash P.a
  j : Cash P.j
  T (v i) : Cash (P.T v i)
  σ : Cash P.σ
  δ : Cash P.δ
  κ : Cash P.κ
  D : Cash P.D

lemma Cashy.offset {P : Dialect J C A I} (h : P.Cashy) : Cash P.offset :=
  ((show Cash 5 from ⟨5, by norm_num⟩).mul h.D).mul (h.σ.mul h.j)

end Dialect

structure Resonant (R : (Z → ℝ) → Prop) : Prop where
  const {c} : Cash c → R (fun _ => c)
  add {f g} : R f → R g → R (fun z => f z + g z)
  mul {c f} : Cash c → 0 ≤ c → R f → R (fun z => c * f z)
  min {f g} : R f → R g → R (fun z => min (f z) (g z))

namespace Resonant

variable {R : (Z → ℝ) → Prop} (r : Resonant R)
include r

lemma sub {c} (hc : Cash c) {f} (h : R f) : R (fun z => f z - c) :=
  r.add h (r.const hc.neg)

lemma div {c} (hc : Cash c) (h0 : 0 ≤ c) {f} (h : R f) : R (fun z => f z / c) := by
  simpa only [← div_eq_inv_mul] using r.mul hc.inv (inv_nonneg.mpr h0) h

lemma sum {B : Type*} {s : Finset B} {f : Z → B → ℝ}
    (h : ∀ i ∈ s, R (fun z => f z i)) : R (fun z => ∑ i ∈ s, f z i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact r.const Cash.zero
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact r.add (h b (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma inf {B : Type*} {s : Finset B} {f : Z → B → ℝ}
    (ne : s.Nonempty) (h : ∀ i ∈ s, R (fun z => f z i)) : R (fun z => s.inf' ne (f z)) := by
  classical
  induction ne using Finset.Nonempty.cons_induction with
  | singleton => simp only [Finset.inf'_singleton]; exact h _ (Finset.mem_singleton_self _)
  | @cons b s _ hs ih =>
      simp only [Finset.inf'_cons hs]
      exact r.min (h b (Finset.mem_cons_self ..)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

end Resonant

variable [Fintype J] [LinearOrder J] [Fintype C] [LinearOrder C] [Nonempty C]
  {P : Dialect J C A I}

/-- pad, chunk; apex, shallow, deep. -/
abbrev Dialect.Beam (P : Dialect J C A I) :=
  Option J ⊕ Knot J C P.d × Option Bool

def Soundings.bill (s : Soundings P) : P.Beam → ℝ
  | .inl none => s.pad
  | .inl (some t) => s.chunk t
  | .inr (k,none) => (s.tip k).apex
  | .inr (k,some false) => (s.tip k).shallow
  | .inr (k,some true) => (s.tip k).deep

structure Singer (R : (Z → ℝ) → Prop) (s : Z → Speech A I) (P : Dialect J C A I) : Prop where
  cap : R (fun x => (s x).cap)
  z (a) : R (fun x => (s x).z a)
  combine (v i) : R (fun x => P.bias (s x).z v + (s x).x v i)

variable {R : (Z → ℝ) → Prop}
omit [Fintype J] [LinearOrder J] [Fintype C] [LinearOrder C] [Nonempty C] in
private lemma regular_bias (r : Resonant R) (c : P.Cashy) (s : Z → Speech A I)
    (h : Singer R s P) :
    (∀ v, R (fun x => P.bias (s x).z v)) ∧ R (fun x => P.gate (s x).z) := by
  have m (v : Option A) : R (fun x => Simplex.read (s x).z v) := by
    cases v
    · exact r.const Cash.zero
    · exact h.z _
  constructor
  · intro v
    exact r.mul c.j P.pos.le (r.add (r.mul c.a P.common.le (r.sum fun _ _ => h.z _)) (m v))
  · exact r.mul c.j P.pos.le (r.add (r.const ⟨10, by norm_num⟩)
      (r.mul ⟨3, by norm_num⟩ (by norm_num) (r.inf Finset.univ_nonempty fun _ _ => m _)))

private lemma rival_formula (s : Speech A I) (k : Knot J C P.d) :
    s.rival P k =
      ∑ _ ∈ k.keep, P.offset +
        (∑ t ∈ k.keep \ tied k.colors, (s.grid P).bid t) +
        ∑ t ∈ tied k.colors, (∑ i ∈ k.colors t, (s.grid P).cost t i)/(k.colors t).card := by
  simp only [Speech.rival, Speech.raw, Grid.penalty, Finset.sum_add_distrib]
  rw [← Finset.sum_sdiff k.tied_keep (f := (s.grid P).bid), add_assoc, add_assoc, add_assoc,
    ← Finset.sum_add_distrib]
  exact congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => by
    rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (Nat.cast_pos.mpr
        (Finset.card_pos.mpr (k.chamber.nonempty t))).ne', add_sub_cancel]))

lemma Singer.bills (r : Resonant R) (f : P.Fit) (c : P.Cashy)
    {s : Z → Speech A I} (h : Singer R s P) (b : P.Beam) :
    R (fun z => ((s z).sounds P).bill b) := by
  obtain ⟨bias,gate⟩ := regular_bias r c s h
  have o := r.const c.offset
  have σ := f.small_.sigma.le
  have floor := r.min (r.add o (r.mul c.σ σ gate)) h.cap
  have cost (t e) : R (fun x => ((s x).grid P).cost t e) := by
    obtain ⟨⟨v,i⟩,rfl⟩ := P.label.symm.surjective e
    simp only [Speech.grid,Canvas.cost_label, ← add_sub_assoc]
    exact r.add (r.mul c.σ σ (r.sub (c.T v i) (h.combine v i))) (r.const (c.δ.mul (Cash.nat _)))
  have bid (t) : R (fun x => ((s x).grid P).bid t) :=
    r.inf Finset.univ_nonempty fun _ _ => cost t _
  have chunk (t) : R (fun x => (s x).chunk P t) :=
    r.min (r.add o (bid t)) floor
  rcases b with (_|t)|⟨k,b⟩
  · exact r.min (r.add o (r.mul c.σ σ (bias none))) floor
  · exact chunk t
  · have rival : R (fun x => (s x).rival P k) := by
      simp only [rival_formula]
      exact r.add (r.add (r.sum fun _ _ => o) (r.sum fun t _ => bid t))
        (r.sum fun t _ => r.div (Cash.nat _) (Nat.cast_nonneg _) (r.sum fun _ _ => cost t _))
    have apex : R (fun x => ((s x).tip P k).apex) := r.sum fun t _ => chunk t
    rcases b with _|(_|_)
    · exact apex
    · exact r.min apex (r.sub c.κ rival)
    · exact r.min apex (r.sub (Cash.mul ⟨2, by norm_num⟩ c.κ) rival)

end OAI.NumberTheory.Langlands.LatticeModifications.Link
