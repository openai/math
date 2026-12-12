module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LinearQueries
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseGauge

/-! # Uniform phase bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

omit [Digit] in
lemma uniform {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {S : Set P} (hS : IsCompact S) {goal : ℕ → P → Prop}
    (h : ∀ x ∈ S, ∀ g : ℕ → P, (∀ n, g n ∈ S) → Tendsto g atTop (𝓝 x) →
      ∀ᶠ n in atTop, goal n (g n)) :
    ∀ᶠ n in atTop, ∀ x ∈ S, goal n x := by
  by_contra! fails
  obtain ⟨φ,hφ,f⟩ := extraction_of_frequently_atTop fails
  choose g gs miss using f
  obtain ⟨x,xs,ψ,hψ,hg⟩ := hS.tendsto_subseq gs
  let j := φ ∘ ψ
  have hj : StrictMono j := hφ.comp hψ
  have ex (n) : ∃ m, n ≤ j m := ⟨n,hj.id_le n⟩
  let idx n := Nat.find (ex n)
  have sub (n) : n ≤ j (idx n) := Nat.find_spec (ex n)
  have fix (n) : idx (j n) = n :=
    le_antisymm (Nat.find_min' (ex (j n)) le_rfl) (hj.le_iff_le.mp (sub _))
  have ti : Tendsto idx atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (j n)).mono fun m hm => hj.le_iff_le.mp (hm.trans (sub m))
  obtain ⟨n,hn⟩ := (hj.tendsto_atTop.eventually
    (h x xs ((g ∘ ψ) ∘ idx) (fun _ => gs _) (hg.comp ti))).exists
  apply miss (ψ n)
  change goal (j n) _
  simpa only [Function.comp_apply, fix] using hn

namespace Meter
variable {A : Arena} {m : Meter A} {u d C : ℝ}

lemma eventually_quiet {X : ℕ → Type} {a : ∀ n, A (X n)} {z : ∀ n, X n → ℂ}
    (hd : 0 ≤ d)
    (h : ∀ (Q : ℕ → Type) [∀ n, Alphabet (Q n)] (w : ∀ n, Q n → ℂ),
      (∀ n, EvenList (w n)) → (∀ n q, ‖w n q‖ ≤ d) →
      ∀ᶠ n in atTop, m.fee u (a n) (tone (z n) (w n)) ≤ C) :
    ∀ᶠ n in atTop, m.Quiet u (a n) (z n) d C := by
  have bad (n) : ∃ (Q : Type) (_ : Alphabet Q) (w : Q → ℂ),
      EvenList w ∧ (∀ q, ‖w q‖ ≤ d) ∧
      (m.fee u (a n) (tone (z n) w) ≤ C → m.Quiet u (a n) (z n) d C) := by
    by_cases f : m.Quiet u (a n) (z n) d C
    · exact ⟨Unit, inferInstance, fun _ => 0, ⟨.refl _, by simp⟩, by simpa, fun _ => f⟩
    · unfold Quiet at f
      push Not at f
      obtain ⟨Q,i,w,s,b,c⟩ := f
      exact ⟨Q,i,w,s,b,fun h => (not_lt.mpr h c).elim⟩
  choose Q inst w sw bw fee using bad
  exact (h Q w sw bw).mono fee

variable {X : Type} {a b : A X} {z : X → ℂ} {d' C' : ℝ}

lemma Quiet.mono (h : m.Quiet u a z d C) (hd : d' ≤ d) (hc : C ≤ C') : m.Quiet u a z d' C' :=
  fun Q _ w sw hw => (h Q w sw fun q => (hw q).trans hd).trans hc

lemma Calm.mono (h : m.Calm u a z d C) (hd : d' ≤ d) (hc : C ≤ C') : m.Calm u a z d' C' :=
  fun Q _ w sw hw => (h Q w sw (hw.trans hd)).trans hc

lemma Calm.quiet (h : m.Calm u a z (d^2) C) : m.Quiet u a z d C :=
  fun Q _ w sw hw => h Q w sw (moment_le hw)

lemma Quiet.move [Fold A] {k toll} (h : m.Quiet u a z d C) (law : Laws m k toll)
    (hb : C + 2 * dist b a ≤ C') :
    m.Quiet u b z d C' :=
  fun Q _ w sw hw => (law.lip ..).trans ((add_le_add (h Q w sw hw) le_rfl).trans hb)

lemma Quiet.scale (h : m.Quiet u a z d C) (τ : ℂ) (hd : ‖τ‖ * d' ≤ d) :
    m.Quiet u a (fun x => τ * z x) d' C := by
  rintro Q _ w ⟨e,he⟩ hw
  rw [show tone (fun x => τ * z x) w = tone z (fun q => τ * w q) by
    ext; simp only [tone]; ring]
  apply h
  · exact ⟨e, by simp [he]⟩
  · intro q
    rw [norm_mul]
    apply le_trans _ hd
    gcongr
    exact hw q

end Meter
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
