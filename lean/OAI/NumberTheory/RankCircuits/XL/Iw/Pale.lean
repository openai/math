module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Beam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
local notation "O" => ℤ_[p]
local notation "G" => (ball p 2)
variable {n m d e : ℕ}

variable {f g : ↥(ball p 2) → ℤ_[p]}

open MvPolynomial

def colors (u : G) (i : Fin 4) : ℚ_[p] := (entries u.val i : O)

/-- Integral-valued; exactly polynomial. -/
def Day (d : ℕ) (f : G → O) : Prop :=
  ∃ P : MvPolynomial (Fin 4) ℚ_[p], P.totalDegree ≤ d ∧
    ∀ u, eval (colors u) P = (f u : ℚ_[p])

lemma Day.mono (hf : Day d f) (h : d ≤ e) : Day e f :=
  hf.imp fun _ ⟨h₁,h₂⟩ => ⟨h₁.trans h, h₂⟩

lemma day_const (a : O) : Day d (fun _ => a) :=
  ⟨C a, by simp, fun _ => eval_C _⟩

lemma Day.add (hf : Day d f) (hg : Day d g) : Day d (fun u => f u + g u) := by
  obtain ⟨P,hp,pf⟩ := hf
  obtain ⟨Q,hq,qg⟩ := hg
  exact ⟨P+Q, (totalDegree_add _ _).trans (max_le hp hq), fun u => by
    rw [map_add, pf, qg, PadicInt.coe_add]⟩

lemma Day.mul (hf : Day d f) (hg : Day e g) : Day (d+e) (fun u => f u * g u) := by
  obtain ⟨P,hp,pf⟩ := hf
  obtain ⟨Q,hq,qg⟩ := hg
  exact ⟨P*Q, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq), fun u => by
    rw [map_mul, pf, qg, PadicInt.coe_mul]⟩

lemma Day.scale (hf : Day d f) (a : O) : Day d (fun u => a * f u) :=
  ((day_const (d := 0) a).mul hf).mono (by omega)

/-- Digit expansion with degree step 3. -/
def Pale : ℕ → ℕ → (G → O) → Prop
  | 0, _, _ => True
  | m+1, d, f =>
    ∃ a b, Day d a ∧ Pale m (d+3) b ∧ (∀ u, f u = a u + p.val * b u)

lemma pale_coarse : Pale 0 d f := by rw [Pale]; trivial

lemma Pale.mono (hf : Pale m d f) (h : d ≤ e) : Pale m e f := by
  induction m generalizing d e f with
  | zero => exact pale_coarse
  | succ m ih =>
    rw [Pale] at hf ⊢
    obtain ⟨a,b,ha,hb,he⟩ := hf
    exact ⟨a,b,ha.mono h,ih hb (by omega),he⟩

lemma Pale.previous (hf : Pale (m+1) d f) : Pale m d f := by
  induction m generalizing d f with
  | zero => exact pale_coarse
  | succ m ih =>
    rw [Pale] at hf ⊢
    obtain ⟨a,b,ha,hb,he⟩ := hf
    exact ⟨a,b,ha,ih hb,he⟩

lemma Day.pale (hf : Day d f) (m : ℕ) : Pale m d f := by
  induction m generalizing d f with
  | zero => exact pale_coarse
  | succ m ih =>
    rw [Pale]
    exact ⟨f, _, hf, ih (day_const 0), fun _ => by simp⟩

lemma pale_const (a : O) : Pale m d (fun _ => a) := (day_const a).pale m

lemma Pale.add (hf : Pale m d f) (hg : Pale m d g) :
    Pale m d (fun u => f u + g u) := by
  induction m generalizing d f g with
  | zero => exact pale_coarse
  | succ m ih =>
    rw [Pale] at hf hg ⊢
    obtain ⟨a,b,ha,hb,he⟩ := hf
    obtain ⟨c,e,hc,he',heq⟩ := hg
    exact ⟨_, _, ha.add hc, ih hb he', fun u => by rw [he,heq]; ring⟩

lemma Pale.mul (hf : Pale m d f) (hg : Pale m e g) :
    Pale m (d+e) (fun u => f u * g u) := by
  induction m generalizing d e f g with
  | zero => exact pale_coarse
  | succ m ih =>
    have hg₀ := hg.previous
    rw [Pale] at hf hg ⊢
    obtain ⟨a,b,ha,hb,he⟩ := hf
    obtain ⟨c,r,hc,hr,heq⟩ := hg
    refine ⟨_, fun u => b u * g u + a u * r u, ha.mul hc,
      ((ih hb hg₀).mono (by omega)).add ((ih (ha.pale m) hr).mono (by omega)), ?_⟩
    intro u; simp only [he, heq]; ring

lemma Pale.scale (hf : Pale m d f) (a : O) : Pale m d (fun u => a * f u) :=
  ((pale_const (d := 0) a).mul hf).mono (by omega)

lemma Pale.neg (hf : Pale m d f) : Pale m d (fun u => - f u) := by
  simpa using hf.scale (-1)

lemma Pale.sub (hf : Pale m d f) (hg : Pale m d g) :
    Pale m d (fun u => f u - g u) := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Pale.slide (hf : Pale m (d+3) f) : Pale (m+1) d (fun u => p.val * f u) := by
  rw [Pale]
  exact ⟨_, _, day_const 0, hf, fun _ => (zero_add _).symm⟩

lemma pale_tiny (hf : ∀ u, (p.val : O) ^ m ∣ f u) : Pale m d f := by
  induction m generalizing d f with
  | zero => exact pale_coarse
  | succ m ih =>
    choose b hb using hf
    rw [Pale]
    refine ⟨_, fun u => (p.val : O) ^ m * b u, day_const 0,
      ih (fun _ => dvd_mul_right _ _), ?_⟩
    intro u; rw [hb, pow_succ', zero_add, mul_assoc]

lemma Pale.output (hf : Pale m d f) :
    ∃ g, Day (d + 3*m) g ∧ ∀ u, (p.val : O)^m ∣ g u - f u := by
  induction m generalizing d f with
  | zero => exact ⟨_, day_const 0, by simp⟩
  | succ m ih =>
    rw [Pale] at hf
    obtain ⟨a,b,ha,hb,he⟩ := hf
    obtain ⟨g,hg,h⟩ := ih hb
    refine ⟨_, (ha.mono (by omega)).add ((hg.mono (by omega)).scale p.val), ?_⟩
    intro u
    rw [he, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ (h u)

end OAI.NumberTheory.RankCircuits.XL.Iw
