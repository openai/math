module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Adj

/-! # Complete integral closure and bonds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

/-- Almost integral: powers have bounded denominator. -/
def PowerBound (R : Span F) (x : F) : Prop :=
  ∃ d : F, d ≠ 0 ∧ ∀ k : ℕ, d * x ^ k ∈ R

/-- Completely integrally closed. -/
structure Sealed (R : Span F) : Prop where
  box : Box R
  close : ∀ ⦃x⦄, PowerBound R x → x ∈ R

/-- A prime detecting poles. -/
structure Bond (R P : Span F) : Prop where
  prime : PrimeAt R P
  pulse : ¬ R / P ≤ R

lemma PowerBound.mem_frac (r : Box R) (h : PowerBound R x) : x ∈ frac R := by
  obtain ⟨d,nd,f⟩ := h
  exact r.mem_frac.mpr ⟨d,by simpa using f 0,nd,by simpa using f 1⟩

lemma PowerBound.of_mem (r : Box R) (hx : x ∈ R) : PowerBound R x :=
  ⟨1,one_ne_zero,fun _ => by silk⟩

lemma PowerBound.of_stable (le : M ≤ R) (ne : M ≠ 0) (stable : x ∈ M / M) :
    PowerBound R x := by
  obtain ⟨d,hd,nd⟩ := SetLike.not_le_iff_exists.mp (by silk : ¬M ≤ 0)
  exact ⟨d,by silk,fun _ => by silk⟩

lemma PowerBound.stable (h : PowerBound R x) :
    ∃ M ≤ R, M ≠ 0 ∧ x ∈ M / M := by
  obtain ⟨d,nd,f⟩ := h
  refine ⟨adj ⌜d⌝ x, adj_le.mpr ?_, by silk [le_adj ⌜d⌝ x], by silk [shift_adj ⌜d⌝ x]⟩
  intro a ha k
  silk [f k]

lemma PowerBound.pair (r : Box R) (h : PowerBound R x) (g : PowerBound R y) :
    PowerBound R (x-y) ∧ PowerBound R (x*y) := by
  obtain ⟨M,_,_,_⟩ := h.stable
  obtain ⟨N,_,_,_⟩ := g.stable
  have le : M * N ≤ R := by silk
  have ne : M * N ≠ 0 := by silk
  exact ⟨of_stable le ne (by silk), of_stable le ne (by silk)⟩

def boundSpan (R : Span F) : Span F := hull {x | PowerBound R x}

lemma Box.mem_boundSpan (r : Box R) : x ∈ boundSpan R ↔ PowerBound R x :=
  ⟨hull_induction (PowerBound.of_mem r (zero_mem _))
    (fun _ _ a b => (a.pair r b).1) (fun _ => id), fun h => mem_hull h⟩

lemma Box.le_boundSpan (r : Box R) : R ≤ boundSpan R :=
  fun _ h => r.mem_boundSpan.mpr (PowerBound.of_mem r h)

lemma Box.box_boundSpan (r : Box R) : Box (boundSpan R) :=
  ⟨r.one.trans r.le_boundSpan, Span.mul_le.mpr (by
    simp only [r.mem_boundSpan]
    exact fun _ _ a b => (a.pair r b).2)⟩

lemma Sealed.cancel_pow (s : Sealed R) (hn : 0 < n)
    (hx : x ∈ frac R) (h : x ^ n ∈ R) : x ∈ R := by
  obtain ⟨a,ha,na,f⟩ := s.box.mem_frac.mp hx
  refine s.close ⟨a ^ n, pow_ne_zero _ na, fun k => ?_⟩
  rw [← Nat.mod_add_div k n, pow_add, pow_mul]
  have lt := Nat.mod_lt k hn
  generalize k % n = i at *
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  silk [s.box,mul_pow a x i]

lemma Sealed.trace (s : Sealed R) (le : M ≤ R) (ne : M ≠ 0) :
    R / (M * (R / M)) ≤ R := by
  intro x hx
  have I : M * (R / M) ≤ R := by silk
  refine s.close (PowerBound.of_stable I (by silk [s.box]) ?_)
  silk

lemma Box.bond (r : Box R) (h : Noeth R R) (le : M ≤ R) (g : ¬R / M ≤ R) :
    ∃ P, Bond R P ∧ M ≤ P := by
  obtain ⟨P,⟨p,pulse,w⟩,max⟩ := (h.acc r).maximal
    (p := fun P => Pocket R P ∧ (¬R / P ≤ R) ∧ M ≤ P)
    (fun _ h => ⟨h.1.over,h.1.le⟩) ⟨R*M, by silk⟩
  refine ⟨P,⟨⟨r,p,by silk,?_⟩,pulse⟩,w⟩
  intro x y hx hy hp
  by_contra! bad
  have v (a : F) (ha : a ∈ R) (na : a ∉ P) : R / (P + R * ⌜a⌝) ≤ R := by
    by_contra n
    silk [max ⟨by silk,n,by silk⟩ le_sup_left]
  silk [v x hx bad.1, v y hy bad.2]

lemma Box.bond_test (r : Box R) (h : Noeth R R)
    (test : ∀ P, Bond R P → ∃ d ∈ R, d ∉ P ∧ x*d ∈ R) : x ∈ R := by
  by_contra n
  obtain ⟨P,p,le⟩ := r.bond h (M := R ⊓ (R / ⌜x⌝)) inf_le_left (by silk)
  obtain ⟨_,_,_,_⟩ := test P p
  silk

lemma PrimeAt.outside_pow (p : PrimeAt R P) (hx : x ∈ R) (g : x ∉ P) (k : ℕ) :
    x ^ k ∉ P :=
  (p.surround.pow ⟨hx,g⟩ k).2

lemma PrimeAt.meet (p : PrimeAt R P) {s : Finset (Span F)}
    (h : ∀ I ∈ s, Pocket R I ∧ ¬I ≤ P) :
    ∃ a ∈ R, a ∉ P ∧ ∀ I ∈ s, a ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by silk, by silk, by simp⟩
  | @insert I s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨x,_,_⟩ := SetLike.not_le_iff_exists.mp h.1.2
    obtain ⟨a,ha,ga,w⟩ := ih h.2
    refine ⟨x*a, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨by silk,by silk,by silk,fun J hj => by silk [(h.2 J hj).1, w J hj]⟩

/-- Simultaneous avoidance under a pairing. -/
lemma Over.avoid (m : Over R M) (le : M * N ≤ R)
    {s : Finset (Span F)} (h : ∀ P ∈ s, PrimeAt R P ∧ ¬M * N ≤ P) :
    ∃ x ∈ M, ∀ P ∈ s, x ∉ P / N := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | ne
    · exact ⟨0,zero_mem _,by simp [e]⟩
    obtain ⟨P,hP,min⟩ := s.exists_minimal ne
    obtain ⟨x,hx,w⟩ := ih _ (Finset.erase_ssubset hP)
      (fun Q q => h Q (Finset.mem_of_mem_erase q))
    by_cases g : x ∉ P / N
    · refine ⟨x,hx,fun Q q => ?_⟩
      rcases eq_or_ne Q P with rfl | n
      · exact g
      exact w Q (Finset.mem_erase.mpr ⟨n,q⟩)
    obtain ⟨p,big⟩ := h P hP
    obtain ⟨d,hd,gd,v⟩ := p.meet (s := s.erase P) (fun Q t =>
      let ⟨n,q⟩ := Finset.mem_erase.mp t
      ⟨(h Q q).1.pocket,fun b => n (b.antisymm (min q b))⟩)
    rw [Span.mul_le] at big
    push Not at big
    obtain ⟨y,z,hy,hz,miss⟩ := big
    refine ⟨x+d*y, by silk, fun Q q => ?_⟩
    rcases eq_or_ne Q P with rfl | n
    · silk [d*(y*z)]
    have t := Finset.mem_erase.mpr ⟨n,q⟩
    silk [h Q q,w Q t,v Q t]

theorem Sealed.pick (s : Sealed R) (m : Pocket R M) (ne : M ≠ 0)
    {t : Finset (Span F)} (h : ∀ P ∈ t, Bond R P) :
    ∃ a ∈ M, ∀ P ∈ t, ∃ d ∈ R, d ∉ P ∧ ⌜d⌝ * M ≤ R * ⌜a⌝ := by
  have le : M * (R / M) ≤ R := by silk
  obtain ⟨a,ha,w⟩ := m.over.avoid le (s := t) (fun P hp =>
    ⟨(h P hp).prime, by silk [s.trace m.le ne, (h P hp).pulse]⟩)
  refine ⟨a,ha,fun P hp => ?_⟩
  specialize w P hp
  rw [Span.mem_div] at w
  push Not at w
  obtain ⟨b,_,_⟩ := w
  exact ⟨a*b, by silk⟩

/-- A residue Kummer condition. -/
def CutPower (R : Span F) (n : ℕ) (x : F) : Prop :=
  ∀ t : Finset (Span F), (∀ P ∈ t, Bond R P) →
    ∃ a ∈ R, ∃ b ∈ R, a ^ n = x * b ∧ (∀ P ∈ t, b ∉ P)
end OAI.NumberTheory.RankCircuits.XL.Silk
