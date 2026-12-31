module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Blade
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Charge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Strip

/-!
# Hearing a stack in parallel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {t : Terrain} {d e e' j : Desk t} {I J : Type}

variable {R : Type} [CommRing R] {k : ℕ}

/-- Component thresholds needed for certifying. -/
inductive Mic (R : Type) [CommRing R] (k : ℕ)
  | offset
  | row (h : Bool)
  | positive (A : Block R k)
  | negative (A : Block R k)

namespace Mic
variable (m : Mic R k) (x : Blade R k d)

def score : Score d.F.Single := match m with
  | offset => x.O.pos
  | row h => (x.C.D 0 0 h).pos
  | positive A => (x.C.X A).pos
  | negative A => (x.C.X A).neg

def cut (p : ℝ) := (m.score x).ge p

lemma cut_push (f : d.Push e) (p) :
    m.cut (x.push f) p = f.f (m.cut x p) := by cases m <;> rfl

lemma cut_tensor (y : Blade R k e) {f : d.Push j} {g : e.Push j} (F : Desk.Fusion f g) (p q) :
    f.f (m.cut x p) ⊓ g.f (m.cut y q) ≤ m.cut (x.tensor y F) (p+q) := by
  have a := earn (F:=f.fone.mapScore (m.score x)) (G:=g.fone.mapScore (m.score y))
    (a:=p) (b:=q) inf_le_left inf_le_right
  cases m <;> exact a
end Mic

lemma finsum_pair [Finite I] [Finite J] (f : I ⊕ J → ℝ) :
    ∑ᶠ i, f i = (∑ᶠ i, f (Sum.inl i)) + ∑ᶠ i, f (Sum.inr i) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype,Fintype.sum_sum_type]

lemma finsum_eq [Finite I] (a : J ≃ I) (f : J → ℝ) :
    ∑ᶠ i, f i = ∑ᶠ i, f (a.symm i) := by
  let := Fintype.ofFinite I
  let := Fintype.ofEquiv I a.symm
  simp only [finsum_eq_sum_of_fintype, Equiv.sum_comp]

lemma finsum_const [Finite I] (x : ℝ) :
    ∑ᶠ _i : I, x = Nat.card I * x := by
  let := Fintype.ofFinite I
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

/-- Amplification guarantee. -/
def Chorus (u : I → d.Push e) (x : I → Blade R k d) (y : Blade R k e) : Prop :=
  ∀ (m : Mic R k) (p : I → ℝ), box u (fun i => m.cut (x i) (p i)) ≤ m.cut y (∑ᶠ i, p i)

namespace Stack
variable {c : Nat.Primes → ℤ → R} {r : ℝ} {l : Set (Fin k)}
  {u : I → d.Push e}

lemma sing (h : Stack u) {x : I → Blade R k d} {q o : I → ℝ}
    (p : ∀ i, (x i).Sharp c r l (q i) (o i)) :
    ∃ y, Chorus u x y ∧ y.Sharp c r l (∑ᶠ i, q i) (∑ᶠ i, o i) := by
  induction h with
  | one f =>
    rw [finsum_unique,finsum_unique]
    refine ⟨_,fun m t => ?_,(p _).push f⟩
    rw [box_one,finsum_unique,m.cut_push]

  | @fork _ _ _ _ _ _ _ f g hu hv F rich ih ih' =>
    obtain ⟨y,s,j⟩ := ih (fun i => p (.inl i))
    obtain ⟨z,t,j'⟩ := ih' (fun i => p (.inr i))
    have := hu.finite
    have := hv.finite
    rw [finsum_pair, finsum_pair o]
    refine ⟨_,fun m a => ?_, j.tensor F rich j'⟩
    rw [box_forks,finsum_pair]
    exact (inf_le_inf (f.f.mono (s m (a ∘ Sum.inl)))
      (g.f.mono (t m (a ∘ Sum.inr)))).trans (m.cut_tensor y z F ..)

  | relabel hu a ih =>
    have := hu.finite
    obtain ⟨y,s,j⟩ := ih (fun i => p (a.symm i))
    rw [finsum_eq a q,finsum_eq a o]
    refine ⟨_,fun m t => ?_,j⟩
    rw [box_equiv, finsum_eq a]
    exact s m _

lemma power (h : Stack u) {x : Blade R k d} {q o}
    (p : x.Sharp c r l q o) :
    ∃ y, Chorus u (fun _ => x) y ∧ y.Sharp c r l (Nat.card I*q) (Nat.card I*o) := by
  have := h.finite
  simpa only [finsum_const] using h.sing (fun _ => p)

end Stack

namespace Chorus
variable {u : I → d.Push e} {x : I → Blade R k d} {y : Blade R k e}
  (h : Chorus u x y)
include h

lemma push (f : e.Push j) : Chorus (fun i => f.comp (u i)) x (y.push f) := by
  intro m a
  rw [← box_push,m.cut_push]
  exact f.f.mono (h m a)

variable [Finite I]

lemma constant (m) (a) : box u (fun i => Mic.cut m (x i) a) ≤ m.cut y (Nat.card I * a) := by
  simpa only [finsum_const] using h m (fun _ => a)

lemma pivot (q s) :
    box u (fun i => (x i).C.pivot q s) ≤ y.C.pivot (Nat.card I*q) (Nat.card I*s) := by
  refine le_iInf₂ fun A hA => le_inf ?_ ?_
  · rw [Chamber.hot,mul_left_comm, ← mul_sub]
    exact (box_mono u (fun i => (x i).C.pivot_hot hA)).trans (h.constant (.positive _) _)
  · rw [Chamber.cold,mul_left_comm, ← mul_neg, ← mul_sub]
    exact (box_mono u (fun i => (x i).C.pivot_cold hA)).trans (h.constant (.negative _) _)

lemma test (q s) :
    box u (fun i => (x i).C.test q 0 s) ≤ y.C.test (Nat.card I*q) 0 (Nat.card I*s) := by
  apply le_inf
  · exact (box_mono u (fun _ => inf_le_left)).trans (h.pivot ..)
  refine le_iInf fun b => ?_
  rw [← mul_sub]
  exact (box_mono u (fun i => (x i).C.test_row b)).trans (h.constant (.row b) _)

end Chorus

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
