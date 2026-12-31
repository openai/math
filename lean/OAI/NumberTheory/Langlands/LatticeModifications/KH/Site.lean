module

public import OAI.NumberTheory.Langlands.LatticeModifications.GeoBond
public import OAI.NumberTheory.Langlands.LatticeModifications.Province

/-!
# A KH yaw site
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

/-- A site in a unary orchard: depth and fee for the EP calibration,
and prediction R of horizontal cost. -/
structure Site (P : Province l) where
  D : ℝ
  e : P.O.Fee
  R : (S.clock.Pigment → ℝ) → ℝ → ℝ

namespace Site

variable {P : Province l} (s : Site P)

/-- VP calibration (or part of one).
If `standard` is false we do not require the pay identity, only
that the palette remains live at these fees (and some other
basic properties). This will be a hypothesis for deriving Salary. -/
structure Pays (K : Set S.clock.Color) (a : ℝ) (standard : Bool := true) : Prop where
  pos : 0 < s.D
  bounds : ∀ t, s.e t ∈ Icc 0 s.D
  mem : s.e ∈ P.O.costs
  live : ∀ c ∈ K, ∀ side, ∀ y ∈ Icc 0 a,
    P.O.Live (S.clock.ink side c) (y • s.e)
  cont : Continuous (Function.uncurry s.R)
  pay_if : standard → ∀ x y, P.O.pay x (y • s.e) = s.D * ∫ z in 0..y, s.R x z
  zero (x) : s.R x 0 = 0

lemma pays {Z} (g : GeoBond P.O Z s.D s.R s.e)
    (cont : Continuous (Function.uncurry s.R)) (zero : ∀ x, s.R x 0 = 0)
    {K a} (h : ∀ c ∈ K, ∀ side, ∀ y ∈ Icc 0 a, Z (S.clock.ink side c) y) :
    s.Pays K a :=
  ⟨g.pos,g.bounds,g.mem,fun _ hc b _ hy => g.live (h _ hc b _ hy),cont,fun _ => g.pay,zero⟩

namespace Pays

variable {s} {K a}

lemma pay (g : s.Pays K a) (x y) :
    P.O.pay x (y • s.e) = s.D * ∫ z in 0..y, s.R x z := g.pay_if rfl _ _

variable {standard : Bool}

lemma mono (g : s.Pays K a standard) {K' b} (k : K' ⊆ K) (h : b ≤ a) :
    s.Pays K' b standard :=
  { g with live := fun _ hx _ _ hy => g.live _ (k hx) _ _ ⟨hy.1,hy.2.trans h⟩ }

variable (g : s.Pays K a standard) (ok : P.O.Sound)
include g ok

lemma live_sum {ι : Type*} (d : ι → Bool) (t : ι → S.clock.Color)
    (B : Finset ι) (w : ι → ℝ)
    (n : B.Nonempty)
    (p : ∀ i ∈ B, 0 < w i)
    (h : ∀ i ∈ B, t i ∈ K)
    {y : ℝ} (e : y ∈ Icc 0 (a * ∑ i ∈ B, w i)) :
    P.O.Live (∑ i ∈ B, w i • S.clock.ink (d i) (t i)) (y • s.e) := by
  let z := y / ∑ i ∈ B, w i
  have r := Finset.sum_pos p n
  have hz : z ∈ Icc 0 a := ⟨div_nonneg e.1 r.le,(div_le_iff₀ r).mpr e.2⟩
  have yc : y = ∑ i ∈ B, w i * z := by rw [← Finset.sum_mul, mul_div_cancel₀ _ r.ne']
  rw [yc, Finset.sum_smul]
  clear yc r e
  clear_value z
  classical
  induction n using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.sum_singleton, mul_smul]
    exact (g.live _ (h i (by simp)) _ _ hz).smul ok (p i (by simp))
  | cons i B _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, mul_smul]
    exact ((g.live _ (h i (by simp)) _ _ hz).smul ok (p i (by simp))).add
      (ih (fun j m => p j (by simp [m])) (fun j m => h j (by simp [m]))) ok

lemma live_pigment (t : Schedule S.clock) {A : Badges} (n : A.Nonempty)
    (h : ∀ b ∈ A, t.color b.col ∈ K)
    {y : ℝ} (e : y ∈ Icc 0 (a * ∑ b ∈ A, (b.q:ℝ))) :
    P.O.Live (t.pigment A) (y • s.e) :=
  g.live_sum ok _ _ _ _ n (fun b _ => by exact_mod_cast b.pos) h e

end Pays
end Site
end OAI.NumberTheory.Langlands.LatticeModifications.KH
