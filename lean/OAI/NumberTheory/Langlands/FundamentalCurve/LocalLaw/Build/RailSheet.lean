module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Rail
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.Names

/-!
# Name shelves at each age, then assemble
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter Topology UL

variable {I : Type} {A : I → Ground} {B C : ℝ × I → Ground} {u : Ultrafilter I}

variable {X : Type} [TopologicalSpace X] {m : Mean X}
  {o : ∀ i, Flag (A i)} {D : Chart (base u o) m} {p : X → ℝ}

theorem UL.Names.move (b : Move) {x y z : ∀ i, Flag (A i)}
    {f g h : X → ℝ} (hx : Names D x f) (hy : Names D y g) (hz : Names D z h)
    (e : ∀ s, h s = b.val (f s) (g s)) :
    Approx u z (fun i => b.pos (x i) (y i)) := by
  obtain rfl := funext e
  refine hz.approx ?_
  cases b with
  | up => exact hx.sup hy
  | down => exact hx.inf hy
  | shift => exact hx.shift _
  | mix t =>
    obtain ⟨_,a,c⟩ := hx
    obtain ⟨_,d,r⟩ := hy
    obtain ⟨_,k,-⟩ := hz
    rw [← blend_in_chart D a k d t (fun _ => rfl)] at k
    exact ⟨_,k,c.blends r _⟩

private theorem decreasing {f : ℕ → X → ℝ} (hf : Antitone f)
    (h : ∀ n, ∃ x, Names D x (f n)) :
    ∃ x, Antitone x ∧ ∀ n, Names D (x n) (f n) := by
  choose y g using h
  let x : ℕ → ∀ i, Flag (A i) := Nat.rec (y 0) (fun n t => t ⊓ y (n+1))
  refine ⟨x, antitone_nat_of_succ_le (fun _ => inf_le_left), ?_⟩
  intro n
  induction n with
  | zero => exact g 0
  | succ n ih =>
    simpa only [inf_eq_right.mpr (hf (Nat.le_succ n))] using ih.inf (g (n+1))

structure Sheet (R : Rail A B C) (D : Chart (base u o) m) (p : X → ℝ) where
  row : (X → ℝ) → (X → ℝ) → Row A
  names {v f : X → ℝ} (hv : Shape p v) (hf : Shape p f) (r n) :
    Names D ((row v f).shelf r n) (fun s => f s - R.age r n * v s)

theorem Rail.sheet (R : Rail A B C)
    (supply : ∀ f, PL p f → ∃ x, Names D x f) : Nonempty (Sheet R D p) := by
  have h (v f : X → ℝ) : ∃ row : Row A, Shape p v → Shape p f → ∀ r n,
      Names D (row.shelf r n) (fun s => f s - R.age r n * v s) := by
    by_cases k : Shape p v ∧ Shape p f
    · choose x a j using fun r => decreasing (f := fun n s => f s - R.age r n * v s)
        (fun _ _ e _ => sub_le_sub_left (mul_le_mul_of_nonneg_right (R.mono r e) (k.1.nn _)) _)
        (fun _ => supply _ (k.2.pl.sub (k.1.pl.smul _)))
      exact ⟨⟨x,a⟩,fun _ _ => j⟩
    · exact ⟨⟨fun _ _ => o,fun _ => antitone_const⟩,fun a b => (k ⟨a,b⟩).elim⟩
  choose row k using h
  exact ⟨⟨row, k _ _⟩⟩

def Rail.charge (R : Rail A B C) (t : ℝ) (ht : 0 ≤ t)
    (x : ∀ i, Flag (A i)) : Row A where
  shelf r n i := roll (-(R.age r n * t)) (x i)
  anti r _ _ k _ := roll_mono (neg_le_neg (mul_le_mul_of_nonneg_right (R.mono r k) ht)) _

namespace Sheet

variable {R : Rail A B C} (S : Sheet R D p)

def q (v f) := R.cat (S.row v f)

theorem twine : Twine m p (nest u) S.q where
  gaps hv hf hg := R.gaps _ _ _ (fun r n => by
    simpa using (S.names hv hf r n).gaps (S.names hv hg r n))
  move b _ _ _ _ _ _ hv hf hw hg hy hh e := by
    unfold q
    rw [← R.cat_move b]
    exact R.approx _ _ (fun r n => (S.names hv hf r n).move b (S.names hw hg r n)
      (S.names hy hh r n) (e _ (R.nonneg r n)))

theorem charge (t : ℝ) (ht : 0 ≤ t) (f) (hf : Shape p f) (x) (hx : Names D x f) :
    Approx (nest u) (R.cat (R.charge t ht x)) (S.q (fun _ => t) f) := by
  have k : Shape p (fun _ => t) := ⟨.const _,fun _ => ht⟩
  exact R.approx _ _ (fun r n => (hx.shift _).approx (S.names k hf r n))

theorem ref (hp : Shape p p) (r n) :
    Names D ((S.row p 0).shelf r n) ((-R.age r n) • p) := by
  have e : (-R.age r n) • p = (fun s => 0 - R.age r n * p s) := by ext; simp
  rw [e]
  exact S.names hp .zero r n

end Sheet
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
