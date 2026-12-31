module

public import OAI.NumberTheory.Langlands.Register
public import OAI.NumberTheory.Langlands.SessionFrame
import OAI.NumberTheory.Langlands.Equip.EquipPlus

/-!
# Frame support inside a register
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Exhibit

variable {Ω A X : Type} [Finite Ω] [Nonempty Ω]
  (e : Exhibit A Ω) (s : Stripe A X)

/-- Lift the stripe to the bigger alphabet. -/
def stripe : Stripe Ω X where
  base := e.read s.base
  x w := s.x (e.code w).1
  equip := by
    have h : Equip (fun w => (s.base.part.label (e.code w).1, s.x (e.code w).1)) :=
      s.equip.comp (Equip.prod_fst.comp (Equip.equiv e.code))
    apply h.weaken (e.read s.base).equip h.right _ (fun _ _ h => h)
    intro a b hx
    exact Quotient.sound ((e.same_read ..).mpr (Quotient.exact hx))

@[simp] theorem base_stripe : (e.stripe s).base = e.read s.base := rfl

@[simp] theorem full_stripe : (e.stripe s).full = e.read s.full := by
  ext
  simp [stripe, Stripe.full_same]

@[simp] theorem start_stripe (d : StairSide) :
    d.start (e.stripe s) = e.read (d.start s) := by
  cases d <;> simp [StairSide.start]

@[simp] theorem finish_stripe (d : StairSide) :
    d.finish (e.stripe s) = e.read (d.finish s) := by
  cases d <;> simp [StairSide.finish]

theorem read_stripe [Finite X] (p : Reading X) :
    (e.stripe s).read p = e.read (s.read p) := by
  ext; simp [stripe, Stripe.read_same]

@[simp] theorem along_stripe {κ ι R : Type} [CommRing R] [Finite R] [Finite κ]
    [Fintype ι] (s : Stripe A (κ → ι → R)) (d : StairSide) (c : ι → R) :
    (e.stripe s).along d c = e.read (s.along d c) := by
  cases d <;> exact e.read_stripe _ _

end Exhibit

namespace Panel.Session

open ArithmeticGeometry.Langlands Geometry.Langlands

open Filter Topology

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} {S : Session U Ω}
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ι : Type} [Fintype ι] {n : τ → ℕ}
  {δ : ι → τ → Type}

/-- Frame condition on local stripe vectors.
At negligible precision cost, the vectors on each layout reduce
from vectors close to a common approximate basis. -/
def Framed (S : Session U Ω) (κ : τ → Type)
    (v : ∀ j i, δ j i → ι → Word K (n i)) : Prop :=
  ∃ k : τ → ℕ,
    Tendsto (fun i => (S.P i).rate * Nat.card (κ i) * k i) U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, ∃ f : ι → ι → K, ApproxBasis f (k i) ∧
      ∀ j a, ∃ r, Word.redVec (n i) r = v j i a ∧
        dist r (f j) ≤ (((resChar K).val : ℝ) ^ (k i + 1))⁻¹

variable {κ : τ → Type} {v : ∀ j i, δ j i → ι → Word K (n i)}

theorem Framed.to_lifts (hv : S.Framed κ v) :
    ∃ (k : τ → ℕ) (r : ∀ j i, δ j i → ι → K),
      Tendsto (fun i => (S.P i).rate * Nat.card (κ i) * k i) U.f (𝓝 0) ∧
      (∀ᶠ i in U.f, ∃ f, ApproxBasis f (k i) ∧
        ∀ j a, dist (r j i a) (f j) ≤ (((resChar K).val : ℝ) ^ (k i + 1))⁻¹) ∧
      ∀ᶠ i in U.f, ∀ j a, Word.redVec (n i) (r j i a) = v j i a := by
  obtain ⟨k, hk, h⟩ := hv
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.mp h
  choose! f hf he using hs'
  choose! r hr hd using he
  exact ⟨k, fun j i a => r i j a, hk, eventually_iff_exists_mem.mpr
    ⟨s, hs, fun i hi => ⟨f i, hf i hi, hd i hi⟩⟩,
    eventually_iff_exists_mem.mpr ⟨s, hs, hr⟩⟩

variable [∀ i, Finite (κ i)] [∀ j i, Finite (δ j i)]
  [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
  {A : τ → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]

theorem Register.support [API] [FrameAPI]
    (r : Register S A) (d : StairSide)
    (s : ∀ i, Stripe (A i) (κ i → ι → Word K (n i)))
    {L : ∀ j, S.Layouts (δ j)}
    (hL : ∀ j, S.Clean (L j)) (hv : S.Framed κ v)
    {x : ι → S.Flag} {J : S.Flag}
    (hx : ∀ j,
      coneAdd (x j) (S.book (fun i => (r.e i).put (d.start (s i)).point)) =
      S.eval (L j) (fun i a => (r.e i).put ((s i).along d (v j i a)).point))
    (hJ : coneAdd (S.book (fun i => (r.e i).put (d.finish (s i)).point)) J =
      S.book (fun i => (r.e i).put (d.start (s i)).point)) :
    FrameSupport x J := by
  obtain ⟨k, f, hk, hf, he⟩ := hv.to_lifts
  refine FrameAPI.support S d (fun i => (r.e i).stripe (s i)) L f hk ?_ hL hf ?_ ?_
  · simp only [Exhibit.full_stripe, Exhibit.point_read]
    exact r.mild_point
  · intro j
    simp only [Exhibit.start_stripe, Exhibit.along_stripe, Exhibit.point_read]
    rw [hx]
    refine S.eval_congr (hL j) r.calm_point (he.mono fun i hi => ?_)
    funext a
    rw [hi]
  · simpa only [Exhibit.start_stripe, Exhibit.finish_stripe, Exhibit.point_read]

end Panel.Session
end OAI.NumberTheory.Langlands
