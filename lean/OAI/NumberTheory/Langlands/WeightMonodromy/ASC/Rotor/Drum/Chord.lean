module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Tray
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Bell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Credible

/-! The primary bell charge merges with local loss. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
    {v : R.Place} {s : Specialization v} {p : Nat.Primes}
    {d : Drum R K} (h : M.Valid) {A : Alphabet}

private theorem chord (ht : d.Tray p s) (j : (d.shell M A).Cut → ℝ)
    (hj : s.Credible v.len _ j) {x y} (hx : d.Fits x) (hy : d.Fits y) :
    d.cash h (s.lossAt v.len) j x + d.cash h (s.lossAt v.len) j y ≤
      d.cash h (s.lossAt v.len) j (x ⊓ y) + d.cash h (s.lossAt v.len) j (x ⊔ y) := by
  have ho := ht.hoop M A
  have proper := ho.proper h (hx.sup hy)
  rw [strands_sup] at proper
  have le := hj.uncross proper (ho.noOverlap h _ _)
  rw [← d.strands_inf, ← d.strands_sup] at le
  rw [add_comm _ (d.cash _ _ _ (x ⊔ y))]
  exact le

variable [LMS.CompletionTheory.{0}]

/-- A credible halo charges no more than the local excess. -/
def Credible (s : Specialization v) (l : Halo v) : Prop :=
  ∀ (X : Row R.B), X.bdl.Neutral → ∀ z, s.Credible v.len X.bdl (fun u => l.value X u z)

theorem Tray.consistent (ht : d.Tray p s) {l : Halo v} (hl : Credible s l)
    {H : Alphabet} (q : v.system (M.r.row H)) :
    d.Consistent h (s.lossAt v.len) (d.bell l q) where
  pad g f _ _ := d.bell_pad _ _ h g f _
  blend := by
    intro A g x y hx hy
    refine chord h ht _ ?_ hx hy
    exact hl (cabin M.r d.row A) (d.slots.neutral.tensor (M.r.neutral A)) _

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
