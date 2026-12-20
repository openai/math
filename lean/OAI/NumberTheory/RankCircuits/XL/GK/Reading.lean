module

public import OAI.NumberTheory.RankCircuits.XL.GK.Canvas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

variable {N : ℕ} [NeZero N] {p : Primes}

def Reading (N : ℕ) [NeZero N] (n : ℕ) (w : V p) (b : ℂ) : Prop :=
  ∃ L : Subfield ℂ, NumberField L ∧ ∃ G ∈ ink L.toSubring, Mark N w G ∧
    Fleck (stock L p) p.val n (G^p.val) b

/-- Invisible below n, i.e., the reading has reached n. -/
def Hidden (N : ℕ) [NeZero N] (n : ℕ) (w : V p) : Prop :=
  ∃ b, Reading N n w b

variable {n : ℕ} {w w' : V p} {b b' : ℂ} {G G' : ℂ⟦X⟧}

lemma Mark.one : Mark N (0 : V p) 1 :=
  ⟨1,Rep.one,by simp⟩

lemma Mark.mul (h : Mark N w G) (h' : Mark N w' G') :
    Mark N (w+w') (G * G') := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨f',hf',e'⟩ := h'
  exact ⟨_,hf.add hf',by rw [map_mul,e,e',map_mul,mul_pow]⟩

lemma Reading.kill (h : Reading N n w b) : p.val • w = 0 :=
  let ⟨_,_,_,_,m,_⟩ := h; m.kill

lemma Reading.value (h : Reading N n w b) : b ∈ atP p :=
  let ⟨_,_,_,_,_,f⟩ := h; (mem_stock.mp f.value).2

lemma Reading.hidden (h : Reading N n w b) : Hidden N n w := ⟨b,h⟩

lemma Reading.zero (hn : 0 < n) : Reading N n (0 : V p) 0 := by
  let E : IntermediateField ℚ ℂ := ⊥
  exact ⟨E.toSubfield,NumberField.of_module_finite ℚ E,1,one_mem _, Mark.one, by rw [one_pow]; exact Fleck.one hn⟩

lemma Reading.add (h : Reading N n w b) (h' : Reading N n w' b') (hn : 0 < n) :
    Reading N n (w+w') (b+b') := by
  obtain ⟨K,hK,G,hg,m,f⟩ := h
  obtain ⟨L,hL,G',hg',m',f'⟩ := h'
  obtain ⟨E,hE,hke,hle⟩ := common K L
  refine ⟨E,hE,_,mul_mem (ink_mono ?_ hg) (ink_mono ?_ hg'),m.mul m',?_⟩
  · exact hke
  · exact hle
  · rw [mul_pow]
    exact (f.widen (stock_mono p hke)).mul (f'.widen (stock_mono p hle)) hn

lemma Reading.sum {ι : Type*} {s : Finset ι} {w : ι → V p} {b : ι → ℂ}
    (hn : 0 < n) (h : ∀ i ∈ s, Reading N n (w i) (b i)) :
    Reading N n (∑ i ∈ s, w i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Reading.zero (N:=N) (p:=p) hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj]))) hn


lemma Reading.nsmul (h : Reading N n w b) (hn : 0 < n) (d : ℕ) :
    Reading N n (d • w) (d*b) := by
  induction d with
  | zero => rw [zero_smul, Nat.cast_zero,zero_mul]; exact Reading.zero hn
  | succ d ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add h hn

lemma Reading.neg (h : Reading N n w b) (hn : 0 < n) :
    Reading N n (-w) (p.val*b-b) := by
  have hp : 1 ≤ p.val := p.prop.pos
  have e : (p.val-1) • w + w = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, h.kill]
  have r := h.nsmul hn (p.val-1)
  rwa [eq_neg_of_add_eq_zero_left e,Nat.cast_sub hp,Nat.cast_one, sub_mul,one_mul] at r

lemma Reading.dead [Canvas] (h : Reading N n (0 : V p) b) (hn : 0 < n) :
    b / p.val ∈ atP p := by
  obtain ⟨L,hL,G,hg,m,f⟩ := h
  exact (mem_stock.mp (f.value_zero p.prop.ne_zero hn
    (m.clean hg f.ink_mem) m.ne)).2


lemma Reading.cut (h : Reading N n w b) {m} (hm : 0 < m) (hlt : m < n) :
    Reading N m w 0 :=
  let ⟨L,hL,G,hg,M,F⟩ := h
  ⟨L,hL,G,hg,M,F.shrink hm hlt⟩

lemma Hidden.cut (h : Hidden N n w) {m} (hm : 0 < m) (hlt : m < n) :
    Reading N m w 0 := let ⟨_,hb⟩ := h; hb.cut hm hlt

lemma Hidden.mono (h : Hidden N n w) {m} (hm : 0 < m) (hle : m ≤ n) :
    Hidden N m w := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact h
  · exact (h.cut hm hlt).hidden

lemma Reading.low [Canvas] (h : Reading N n w b) (hn : 0 < n)
    (h0 : Reading N n w 0) : b / p.val ∈ atP p := by
  have r := h.add (h0.neg hn) hn
  rw [add_neg_cancel, mul_zero, sub_zero, add_zero] at r
  exact r.dead hn

lemma lift_value {L : Subfield ℂ} (hb : b ∈ stock L p)
    (h : b / p.val ∈ atP p) : b / p.val ∈ stock L p :=
  mem_stock.mpr ⟨div_mem (mem_stock.mp hb).1 (natCast_mem ..), h⟩

lemma Reading.grow (h : Reading N n w b) (hn : 0 < n) (hb : b / p.val ∈ atP p) :
    Hidden N (n+1) w :=
  let ⟨L,hL,G,hg,m,f⟩ := h
  let ⟨z,hz⟩ := f.push hn p.prop.ne_zero (lift_value f.value hb)
  ⟨z,L,hL,G,hg,m,hz⟩

lemma Reading.grow_sub (h : Reading N n w b) (h' : Reading N n w' b')
    (hn : 0 < n) (hb : Near p b b') : Hidden N (n+1) (w-w') := by
  rw [sub_eq_add_neg]
  apply (h.add (h'.neg hn) hn).grow hn
  rw [show b + ((p.val:ℂ)*b'-b') = (b-b')+p.val*b' by ring, add_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast p.prop.ne_zero)]
  exact add_mem hb h'.value

variable [Canvas] {L : Subfield ℂ} [NumberField L]

lemma Fine.start (h : Fine L N w G) (hN : 3 ≤ N) (hL : HasRoots L N) :
    Hidden N 1 w :=
  let ⟨b,hb⟩ := h.fleck hN hL p
  ⟨b,L,‹_›,G,h.ink_mem,h.mark,hb⟩

lemma Fine.deep (h : Fine L N w G) (hN : 3 ≤ N) (hL : HasRoots L N)
    (hn : 0 < n) (hw : Hidden N n w) :
    ∃ b, Fleck (stock L p) p.val n (G^p.val) b := by
  induction n, hn using Nat.le_induction with
  | base => exact h.fleck hN hL p
  | succ n hn ih =>
    have old := hw.cut hn (by omega)
    obtain ⟨b,f⟩ := ih old.hidden
    have r : Reading N n w b := ⟨L,‹_›,G,h.ink_mem,h.mark,f⟩
    exact f.push hn p.prop.ne_zero (lift_value f.value (r.low hn old))


lemma Fine.digit (h : Fine L N w G) (hN : 3 ≤ N) (hL : HasRoots L N)
    (hn : 0 < n) (hw : Hidden N n w) :
    ∃ b, Reading N n w b ∧ ∃ d : Alphabet L p.val, spellsNear p b d :=
  let ⟨b,f⟩ := h.deep hN hL hn hw
  ⟨b,⟨L,‹_›,G,h.ink_mem,h.mark,f⟩, spellsNear_exists f.value⟩

omit [Canvas] in
lemma atP_inv_other {q : Primes} (h : p ≠ q) : (p.val : ℂ)⁻¹ ∈ atP q := by
  have : ¬ (q.val:ℤ) ∣ (p.val:ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro hd
    rcases (Nat.dvd_prime p.prop).mp hd with he|he
    · exact q.prop.ne_one he
    · exact h (Subtype.ext he.symm)
  simpa only [Int.cast_natCast] using atP_inv this

/-- Tiny rescaling gives globally integral coefficients. -/
lemma Fine.integral_scaled (h : Fine L N w G) (hN : 3 ≤ N) (hL : HasRoots L N)
    (hn : 0 < n) (hw : Hidden N n w) {c : ℂ} (hc : c^n = (p.val:ℂ)^2) (i : ℕ) :
    IsIntegral ℤ (coeff i (rescale c G)) := by
  apply integral_of_loc
  intro q
  have hcq : c ∈ atP q := atP_pow hn.ne' (hc.symm ▸ pow_mem (natCast_mem ..) 2)
  apply fun e => mem_ink.mp e i
  by_cases he : p = q
  · subst q
    obtain ⟨_,f⟩ := h.deep hN hL hn hw
    apply (f.widen (show stock L p ≤ atP p from inf_le_right)).scaled_root p.prop.ne_zero hcq
    rw [hc,div_self (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero))]
    exact one_mem _
  · obtain ⟨_,f⟩ := h.fleck hN hL q
    apply (f.widen (show stock L q ≤ atP q from inf_le_right)).scaled_root p.prop.ne_zero hcq
    rw [pow_one,div_eq_mul_inv, ← inv_pow]
    exact mul_mem hcq (pow_mem (atP_inv_other he) _)

end OAI.NumberTheory.RankCircuits.XL.GK
