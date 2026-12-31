module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Booth
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Dispersion
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Lift
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.PagesBasic

/-!
# Transport via radio echoes
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

@[expose] public section

open RankMotion
open Panel

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {P : Panel Ω C D} {X : C} {A η : ℝ}
variable {ι : Type} [Fintype ι] {L : Layout X ι}
variable {I G : Type} [Fintype I] [Add G]

/-- Radio parameters (action, mobile depth-to-cost tracked separately). -/
structure Radio (P : Panel Ω C D) (X : C) (I G : Type) [Fintype I] [Add G] where
  v : I → Sb X
  turn : G → Equiv.Perm Ω
  μ : FinLaw (I → G)
  ν : FinLaw (I → G)
  δ : ℝ
  nonneg : 0 ≤ δ
  close : ∃ t ≤ δ, Close t v μ ν

variable (R : Radio P X I G) {B : ℝ}

namespace Radio

def Test (B : ℝ) (n : ℕ) (f : (I → G) → Flag P X) : Prop :=
  Mobile (panelAction P X R.turn) R.v R.δ B n (fun s => (f s).1)

/-- Two flags glued by observing mobile tests. -/
def Echo (B e : ℝ) (n : ℕ) (u v : Flag P X) : Prop :=
  ∃ f, R.Test B n f ∧
    (∀ s ∈ R.μ.support, dist u (f s) ≤ e) ∧
    (∀ s ∈ R.ν.support, dist v (f s) ≤ e)

def crackle (A η B w : ℝ) :=
  √(2 * w) + 3 * noise A η + (1000 * A)^2 / B

/-- At book level, readings communicate through traffic. -/
def Tuned (P : Panel Ω C D) (slot : ι ↪ I) (r : ι → G → Reading Ω) (w : ℝ)
    (p : FinLaw (I → G)) (a : ι → Reading Ω) : Prop :=
  ∀ s ∈ p.support, ∀ i,
    200 * P.rate * (1 + (a i).toll (r i (s (slot i)))) ≤ w

lemma echo [EvalAPI] [BookAPI] (b : Booth P X A η) (mirror : LT.Corner.Mirrors P)
    (slot : ι ↪ I) (h : L.Fine η)
    (rep : L.Represents (R.v ∘ slot)) (small : 18 * L.defect (len C) ≤ R.δ)
    (r : ι → G → Reading Ω)
    (shift : ∀ h i g, (r i g).comap (R.turn h) = r i (g + h))
    {u v} {a d : ι → Reading Ω}
    (hu : Shot P A η L (fun i => (a i).point) u)
    (hv : Shot P A η L (fun i => (d i).point) v)
    (hB : 0 < B) {w : ℝ} (hw : 0 ≤ w)
    (ma : Tuned P slot r w R.μ a) (md : Tuned P slot r w R.ν d) :
    R.Echo B (crackle A η B w) 0 u v := by
  let z (s : I → G) i := (r i (s (slot i))).point
  let f (s : I → G) := LT.Corner.shade B (P.eval L (z s))
  have endpt {x} {a : ι → Reading Ω} {p}
      (hx : Shot P A η L (fun i => (a i).point) x) (t : Tuned P slot r w p a)
      (s) (hs : s ∈ p.support) : dist x (f s) ≤ crackle A η B w := by
    have y : ∀ i, Cheap (z s i) := fun _ => cheap_point _
    refine (dist_triangle x (P.eval L (z s)) _).trans (add_le_add
      (b.listen h hx (b.straight h y) w hw ?_)
      (LT.Corner.shade_small hB (P.evalSpec.thin h (b.calm y))))

    intro i Y
    apply (b.sparse Y ..).trans
    rw [book_rate, ← mul_assoc, mul_comm (200:ℝ), mul_assoc, mul_assoc, ← mul_assoc (200:ℝ)]
    exact mul_le_mul_of_nonneg_left (t s hs i) ((len C).nonneg _)
  exact ⟨f, LT.Shift.mobile P mirror slot rep small hB.le (fun i g => (r i g).point)
    (fun _ _ _ => by rw [← Reading.point_comap, shift]), endpt hu ma, endpt hv md⟩

omit [Finite Ω] [Nonempty Ω] [LengthComplete C]

lemma stack {κ : Type} {u v : κ → Flag P X} {e}
    (echo : ∀ i, R.Echo B e 0 (u i) (v i))
    (l : List κ) (hl : l ≠ []) :
    R.Echo B (l.length * e) l.length (pile u l) (pile v l) := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨f,h,hu,hv⟩ := echo i
    rw [pile_cons, pile_cons]
    by_cases n : l = []
    · subst l
      simp only [pile_nil, coneAdd_zero, List.length_singleton, Nat.cast_one, one_mul]
      exact ⟨_, h.succ, hu,hv⟩
    obtain ⟨g,m,mu,mv⟩ := ih n
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ e]
    refine ⟨fun s => coneAdd (f s) (g s), ?_,
      fun s hs => (dist_coneAdd_le ..).trans (add_le_add (hu _ hs) (mu _ hs)),
      fun s hs => (dist_coneAdd_le ..).trans (add_le_add (hv _ hs) (mv _ hs))⟩
    simp only [Test, Score2.coneAdd_eq]
    exact (h.mono (Nat.zero_le _)).add m

lemma modulus (norm : len C X = 1)
    {n : ℕ} (acc : PairAccuracy B n (1/16) R.δ)
    {e : ℝ} (we : e ≤ 1/8) {u v u' v'}
    (e₁ : R.Echo B e n u v) (e₂ : R.Echo B e n u' v') :
    dist u u' ≤ dist v v' + 1 := by
  obtain ⟨t,le,cl⟩ := R.close
  have unit : len D (P.J X) = 1 := (P.len_J _).trans norm
  have pc {f g} (hf : R.Test B n f) (hg : R.Test B n g) :
      |R.μ.expect (fun s => pairing (f s) (g s)) - R.ν.expect (fun s => pairing (f s) (g s))|
        ≤ 1/16 := by
    have bnd := acc rfl cl le (by rw [unit, mul_one, abs_of_nonneg R.nonneg]) hf hg
    simp only [Score2.pairing_eq]
    rwa [unit, mul_one] at bnd
  obtain ⟨f,hf,fa,fb⟩ := e₁
  obtain ⟨g,hg,ga,gb⟩ := e₂
  let d s := dist (f s) (g s)
  have bound : R.μ.expect (fun s => d s ^ 2) - R.ν.expect (fun s => d s ^ 2) ≤ 1/4 := by
    have en (x y : Flag P X) :
        dist x y ^ 2 = pairing x x + pairing y y - pairing x y - pairing x y := by
      rw [dist_sq_eq, pairing_self, pairing_self]
      ring
    simp only [d, en, FinLaw.expect_sub, FinLaw.expect_add]
    linear_combination (abs_le.mp (pc hf hf)).2 + (abs_le.mp (pc hg hg)).2 +
      2 * (abs_le.mp (pc hf hg)).1
  obtain ⟨s,ms,lo⟩ := R.μ.support.exists_min_image (fun s => d s ^ 2) R.μ.support_nonempty
  obtain ⟨r,mr,hi⟩ := R.ν.support.exists_max_image (fun r => d r ^ 2) R.ν.support_nonempty
  have nn : 0 ≤ d r := dist_nonneg
  have le : d s ≤ d r + 1/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linear_combination bound + R.μ.le_expect lo + R.ν.expect_le hi + nn
  unfold d at le
  linear_combination dist_triangle4 u (f s) (g s) u' + dist_triangle4 (f r) v v' (g r) +
    le + fa _ ms + ga _ ms + fb _ mr + gb _ mr + 4*we +
    dist_comm (g s) u' + dist_comm (f r) v

theorem transfer (norm : len C X = 1)
    {κ : Type} {F : Flag P X} {u v : κ → Flag P X}
    (l : List κ) (hl : l ≠ [])
    (acc : PairAccuracy B l.length (1/16) R.δ)
    {e : ℝ} (we : l.length * e ≤ 1/8)
    (echo : ∀ i, R.Echo B e 0 (u i) (v i))
    (base : R.Echo B e 0 F F) :
    spread F u l ≤ spread F v l + 1 := by
  simpa only [spread, pile_const] using
    R.modulus norm acc we (R.stack echo l hl) (R.stack (fun _ => base) l hl)

end Radio
end

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
