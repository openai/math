module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightProbe

/-!
# Required packet sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves RCost Deep
open scoped Matrix

variable {L : Line ℚ} {A : Cover L} {P : Type}

/-- Regular, small at archimedean places and at primes other than p. -/
structure Short (p : ℕ) (H : ℝ) (u : P → A) : Prop where
  regular (i) : u i ∈ A.reg
  arch (i) (x : A.Pt (algebraMap ℚ ℂ)) : ‖A.z x‖ ≤ 1 → ‖x (u i)‖ ≤ Real.exp H
  other (q : ℕ) [Fact q.Prime] (hne : q ≠ p) (i) :
    A.spectral (algebraMap ℚ ℂ_[q]) (u i) ≤ 1

variable {p l : ℕ} [Fact p.Prime] {F U : Type} [Fintype F] [Fintype U]
  [DecidableEq F] [DecidableEq U] (g : Cloud p l A (F ⊕ U)) (H : ℝ) (s : Shape)

structure Primal (u : s.pack F U l → A) : Prop extends Short p H u where
  val (ω j) : ‖g.value (s.shift F U) (PX.ι p A ∘ u) ω j‖ ≤ 1

structure Dual (v : s.pack F U l → A) : Prop extends Short p H v where
  val (ω j) : ‖g.value (s.shift F U).dual (Eps.reverse (PX.ι p A ∘ v)) ω j‖ ≤ 1

variable {g H s} {ρ h B : ℝ} {n : ℕ}

lemma many_primal
    (hm : Many _ ρ h n (g.Allowed (s.shift F U)))
    (hH : h ≤ H) (hB : H ≤ B) :
    Many _ ρ B n (Primal g H s) :=
  hm.weaken le_rfl (hH.trans hB) fun _ hu _ ha =>
    ⟨⟨hu.regular,
      fun i x hz => (ha i x hz).trans (Real.exp_le_exp.mpr hH),
      hu.other⟩, hu.vertical⟩

lemma many_dual
    (hm : Many _ ρ h n (g.Allowed (s.shift F U).dual))
    (hH : h ≤ H) (hB : H ≤ B) :
    Many _ ρ B n (Dual g H s) := by
  let e : Equiv.Perm (s.pack F U l) := Equiv.prodCongr Fin.revPerm (Equiv.refl _)
  refine (hm.reindex e).weaken le_rfl (hH.trans hB)
    fun v hv _ ha => ⟨⟨fun i => ?_,
      fun i x hz => (ha i x hz).trans (Real.exp_le_exp.mpr hH),
      fun q _ hq i => ?_⟩, hv.vertical⟩
  · simpa using hv.regular (e i)
  · simpa using hv.other q hq (e i)

end OAI.NumberTheory.Transcendence.MumfordTate.B
