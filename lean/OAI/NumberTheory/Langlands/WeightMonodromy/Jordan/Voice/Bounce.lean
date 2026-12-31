module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Song
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Save

/-!
# Returning from a long wait

A local recurrence on word replies gives exact equations on lifts
whenever their house is controlled and the precision is high enough.
This file gives the interface for such propagation and the
consequence (`Bounce`): a box that returns a forbidden saving.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open NumberField Filter Polynomial ArithmeticGeometry.Langlands.Word

variable {G E K ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [Fintype ι]
  {S : Script G E} {V : Voice S K ι}

namespace Voice

open ArithmeticGeometry.Langlands

variable (V) {t : ℕ}

structure Heard (p : E[X]) (r : ℝ) (g : G) (u : ι → Word K t) (x : 𝓞 E) : Prop where
  eq : V.c.red t x = V.note p t g ⬝ᵥ u
  short : ShortOf r x

/-- A return box at stage n from large depth l to medium depth s,
along displacement Dn. First clause: voices heard mid and far away,
at large depth; forcing the primary song (p) at mid into a box.
Second clause: songs at the start and the box imposition at mid,
both at medium depth; forcing that starting song to vanish. -/
def Bounce (p q : E[X]) (D n s l : ℕ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧
    (∀ {g} {u : ι → Word K l} {x y x' y'},
      V.Heard p (mid S.speed D n) g u x →
      V.Heard q (mid S.speed D n) g u y →
      V.Heard p (far S.speed D n) (S.w ^ (2^n : ℕ) * g) u x' →
      V.Heard q (far S.speed D n) (S.w ^ (2^n : ℕ) * g) u y' →
      ShortOf r x) ∧
    ∀ {g} {u : ι → Word K s} {z x},
      V.Heard p (start n) g u z →
      V.Heard p r (S.w ^ (D*n) * g) u x →
      z = 0

/-- Forward equation, when depth is at least C*N. -/
def Clear (p q : E[X]) (a : E) (c D : ℕ) (B : ℝ) (C : ℕ) : Prop :=
  ∀ {N k t : ℕ}, 0 < N → k ≤ D*N → C*N ≤ t →
    ∀ {g} {u : ι → Word K t} {x y y'},
      V.Heard p (B^N) g u x →
      V.Heard q (B^N) g u y →
      V.Heard q (B^N) (S.w ^ k * g) u y' →
      (y' : E) = a ^ k * (y + ((k*c : ℕ) : E) * x)

variable {V} {p q : E[X]} {a : E} {D c : ℕ}

theorem Heard.mono {r g x} {u : ι → Word K t} (h : V.Heard p r g u x)
    {r'} (le : r ≤ r') : V.Heard p r' g u x :=
  ⟨h.eq,h.short.mono le⟩

theorem Clear.main {B C} (h : V.Clear p p a 0 D B C)
    {N k : ℕ} (pos : 0 < N) (len : k ≤ D*N) (fine : C*N ≤ t)
    {g} {u : ι → Word K t} {x x'}
    (h₁ : V.Heard p (B^N) g u x) (h₂ : V.Heard p (B^N) (S.w ^ k * g) u x') :
    (x' : E) = a ^ k * x := by
  simpa using h pos len fine h₁ h₁ h₂

private theorem rates {R : ℝ} (hR : 0 < R) (D : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, start n ≤ B^n ∧ mid R D n ≤ B^n ∧
      mid R D n ≤ B^(2^n : ℕ) ∧ far R D n ≤ B^(2^n : ℕ) := by
  let r := max R 1
  have one : 1 ≤ r := le_max_right ..
  let b := (3/2)*r^D
  have b1 : 3/2 ≤ b := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one)
  have b2 : 1 ≤ b := le_trans (by norm_num) b1
  have bb : b ≤ b*r := le_mul_of_one_le_right (zero_le_one.trans b2) one
  refine ⟨b*r, lt_of_lt_of_le (by norm_num) (b1.trans bb), fun n ↦ ?_⟩
  have h : mid R D n ≤ b^n := by
    rw [mid,start,pow_mul,← mul_pow]
    unfold b r
    gcongr; exact le_max_left ..
  have w : mid R D n ≤ b^(2^n : ℕ) := h.trans (pow_le_pow_right₀ b2 n.lt_two_pow_self.le)
  refine ⟨pow_le_pow_left₀ (by norm_num) (b1.trans bb) _,
    h.trans (pow_le_pow_left₀ (zero_le_one.trans b2) bb _),
    w.trans (pow_le_pow_left₀ (zero_le_one.trans b2) bb _), ?_⟩
  rw [far,mul_pow]
  exact mul_le_mul w (pow_le_pow_left₀ hR.le (le_max_left ..) _) (by positivity)
    (pow_nonneg (zero_le_one.trans b2) _)

def Clears (V : Voice S K ι) (p q : E[X]) (a : E) (c : ℕ) : Prop :=
  ∀ D, ∀ B : ℝ, 0 < B → ∃ C, V.Clear p q a c D B C

def Bounces (V : Voice S K ι) (p q : E[X]) : Prop :=
  ∀ D, ∃ C, ∀ᶠ n in atTop, ∀ s l, C*n ≤ s → C*2^n ≤ l → V.Bounce p q D n s l

theorem Clears.bounces (main : V.Clears p p a 0) (aux : V.Clears p q a c)
    (save : ∀ D, ∀ᶠ n in atTop, Saved S.speed D n a c) :
    V.Bounces p q := by
  intro D
  obtain ⟨B,hB,bd⟩ := rates S.speed_pos D
  obtain ⟨C,h⟩ := main (D+1) B hB
  obtain ⟨C',h'⟩ := aux 1 B hB
  refine ⟨max C C', ?_⟩
  filter_upwards [eventually_gt_atTop 0, save D] with n pos lift
  obtain ⟨r,hr,le,long,short⟩ := lift
  obtain ⟨early,small,big,late⟩ := bd n
  intro s l hs hl
  rw [max_mul_of_nonneg _ _ (Nat.zero_le _), max_le_iff] at hs hl
  refine ⟨r,hr,?_,?_⟩
  · intro _ _ x y x' y' hx hy hx' hy'
    refine long _ _ _ _ hx.short hy.short hx'.short hy'.short ?_ ?_
    · exact h.main (by positivity) (by rw [add_mul,one_mul]; omega)
        hl.1 (hx.mono big) (hx'.mono late)
    · exact h' (by positivity) (by simp) hl.2 (hx.mono big) (hy.mono big) (hy'.mono late)
  · intro _ _ z x hz hx
    apply short
    rw [← h.main pos (by rw [add_mul]; omega) hs.1 (hz.mono early) (hx.mono (le.trans small))]
    exact hx.short

end Voice
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
