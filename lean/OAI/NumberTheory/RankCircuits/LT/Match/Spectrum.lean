module
public import OAI.NumberTheory.RankCircuits.LT.Match.Atom

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.LT.Match

open Filter Topology
open scoped Classical

def Shape.valid (s : Shape) (n : ℕ) : Prop := s = .plain ∨ 0 < n

theorem Shape.family_valid (s : Shape) {p : ℕ → Prop} (h : ∀ n, s.valid n → p n) :
    s.family p := by
  cases s with
  | plain => exact fun n ↦ h n (.inl rfl)
  | diff => exact (eventually_gt_atTop 0).mono fun n hn ↦ h n (.inr hn)

theorem Shape.family_mono {s : Shape} {p q : ℕ → Prop} (hp : s.family p) (h : ∀ n, p n → q n) :
    s.family q := by
  cases s with
  | plain => exact fun n ↦ h n (hp n)
  | diff => exact Eventually.mono hp h

/-- Spectral list with weights on states of type `ι` and readings on channels `A`. -/
structure Tape (A ι : Type*) where
  w : ι → ℂ
  summable : Summable w
  read : ι → A → ℂ
  bdd : ∀ c, Bdd (fun i ↦ read i c)
  real : ∀ i c, star (read i c) = read i c

variable {A ι ι' : Type*}

def scan (s : A → Shape) (x : A → ℂ) (l : List (A × ℕ)) : ℂ :=
  (l.map fun p ↦ (s p.1).sample p.2 (x p.1)).prod

@[simp] theorem scan_nil (s : A → Shape) (x : A → ℂ) : scan s x [] = 1 := rfl

@[simp] theorem scan_cons (s : A → Shape) (x : A → ℂ) (p : A × ℕ) (l : List (A × ℕ)) :
    scan s x (p :: l) = (s p.1).sample p.2 (x p.1) * scan s x l := rfl

namespace Tape
variable (t : Tape A ι) (s : A → Shape)

def sample (l : List (A × ℕ)) : ℂ := ∑' i, t.w i * scan s (t.read i) l

def atom (x : A → ℂ) : ℂ := ∑' i, if t.read i = x then t.w i else 0

private theorem summable_sample (l : List (A × ℕ)) :
    Summable (fun i ↦ t.w i * scan s (t.read i) l) := by
  apply Bdd.summable t.summable
  induction l with
  | nil => exact .const 1
  | cons p l ih => exact ((t.bdd p.1).comp ((s _).continuous_sample p.2)).mul ih

private def cut (c : A) (a : ℂ) : Tape A ι := { t with
  w := fun i ↦ if t.read i c = a then t.w i else 0
  summable := t.summable.indicator _ }

private theorem cut_zero (c : A) (l : List (A × ℕ))
    (h : (s c).family fun n ↦ t.sample s ((c,n)::l) = 0)
    (a : ℂ) : (t.cut c a).sample s l = 0 := by
  simpa [sample, cut, ite_mul] using
    (s c).atom (t.summable_sample s l) (t.bdd c) (fun i ↦ t.real i c)
      (Shape.family_mono h (fun n hn ↦ by
        simpa only [sample, scan_cons, mul_assoc, mul_comm (scan ..)] using hn)) a

private theorem finite_zero (x : A → ℂ) (cs : List A)
    (h : ∀ l : List (A × ℕ), l.map Prod.fst = cs →
      (∀ p ∈ l, (s p.1).valid p.2) → t.sample s l = 0) :
    (∑' i, if ∀ c ∈ cs, t.read i c = x c then t.w i else 0) = 0 := by
  induction cs generalizing t with
  | nil => simpa [sample] using h [] rfl (by simp)
  | cons c cs ih =>
    have hi := ih (t.cut c (x c)) fun l hl hv ↦ cut_zero t s c l ((s c).family_valid
      (fun n hn ↦ h ((c,n)::l) (by simp [hl]) (by simpa using And.intro hn hv))) (x c)
    simpa [cut, ← ite_and, and_comm] using hi

/-- Vanishing mixed samples where the escape exponent may be taken large
(depending on all other moments) implies all atoms vanish. -/
private theorem zero (esc : A)
    (h : ∀ l : List (A × ℕ), (esc :: l.map Prod.fst).Nodup →
      (∀ p ∈ l, (s p.1).valid p.2) →
      (s esc).family fun n ↦ t.sample s ((esc,n)::l) = 0)
    (x : A → ℂ) : t.atom x = 0 := by
  let f (C : Finset A) i := if ∀ c ∈ C, t.read i c = x c then t.w i else 0
  have H (a : A) : ∀ᶠ C : Finset A in atTop, a ∈ C :=
    (eventually_ge_atTop {a}).mono fun _ h ↦ h (by simp)
  have ht : Tendsto (fun C ↦ ∑' i, f C i) atTop (𝓝 (t.atom x)) := by
    apply tendsto_tsum_of_dominated_convergence t.summable.norm
    · intro i
      split
      next e => simp [f, e]
      next e =>
        obtain ⟨c,hc⟩ := Function.ne_iff.mp e
        apply tendsto_const_nhds.congr'
        filter_upwards [H c] with C h
        exact (ite_eq_right (fun h' ↦ hc (h' c h))).symm
    · exact .of_forall fun _ _ ↦ by unfold f; split <;> simp
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [H esc] with C hC
  symm
  have hi := finite_zero (t.cut esc (x esc)) s x (C.erase esc).toList fun l hl hv ↦
    cut_zero t s esc l (h l (by simp [hl, Finset.nodup_toList]) hv) _
  refine (tsum_congr (fun i ↦ ?_)).trans hi
  have he : ((∀ c ∈ C, t.read i c = x c)) ↔ ((∀ c ∈ C.erase esc, t.read i c = x c) ∧
      t.read i esc = x esc) := by
    rw [and_comm]
    nth_rewrite 1 [← Finset.insert_erase hC]
    simp only [Finset.forall_mem_insert]
  simp only [f, cut, he, Finset.mem_toList, ← ite_and]

/-- Extraction theorem comparing two spectral tapes with ratio d. -/
theorem compare (esc : A) (u : Tape A ι') (d : ℂ)
    (h : ∀ l : List (A × ℕ), (esc :: l.map Prod.fst).Nodup →
      (∀ p ∈ l, (s p.1).valid p.2) →
      (s esc).family fun n ↦ t.sample s ((esc,n)::l) = d * u.sample s ((esc,n)::l))
    (x : A → ℂ) : t.atom x = d * u.atom x := by
  let v : Tape A (ι ⊕ ι') := {
    read := Sum.elim t.read u.read
    w := Sum.elim t.w fun i ↦ -(d * u.w i)
    summable := Summable.sum _ t.summable (u.summable.mul_left d).neg
    real := by rintro (i|i); exact t.real i; exact u.real i
    bdd := fun c ↦ by
      obtain ⟨M,h⟩ := t.bdd c
      obtain ⟨N,h'⟩ := u.bdd c
      refine ⟨max M N, ?_⟩
      rintro (i|i)
      · exact (h i).trans (le_max_left ..)
      · exact (h' i).trans (le_max_right ..)
  }
  have hv (l : List (A × ℕ)) : v.sample s l = t.sample s l - d * u.sample s l := by
    unfold sample
    rw [Summable.tsum_sum]
    · simp [v, sub_eq_add_neg, mul_assoc, tsum_neg, tsum_mul_left]
    · exact t.summable_sample ..
    · simpa [Function.comp_def, v, mul_assoc] using ((u.summable_sample s l).mul_left d).neg

  have ha : v.atom x = t.atom x - d * u.atom x := by
    unfold atom
    rw [Summable.tsum_sum]
    · rw [← tsum_mul_left, sub_eq_add_neg, ← tsum_neg]
      simp [v, mul_ite]
      exact tsum_congr fun _ ↦ by split <;> simp
    · exact t.summable.indicator _
    · exact (u.summable.mul_left d).neg.indicator _
  rw [← sub_eq_zero, ← ha]
  exact zero v s esc (fun l hl hv' ↦ Shape.family_mono (h l hl hv')
    (fun _ e ↦ by rw [hv, e, sub_self])) _

/-- When all states at `x` have the same weight `z`, the atom is
just their number times `z`. (`Nat.card` and `tsum` default to zero). -/
theorem atom_eq (x : A → ℂ) {z : ℂ} (h : ∀ i, t.read i = x → t.w i = z) :
    t.atom x = Nat.card {i // t.read i = x} * z := by
  refine (tsum_subtype {i | t.read i = x} t.w).symm.trans ?_
  simp_rw [show (fun i : {i | t.read i = x} ↦ t.w i) = fun _ ↦ z from
    funext fun i ↦ h _ i.2]
  rw [tsum_const, nsmul_eq_mul]
  rfl
