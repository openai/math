module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Zoom

/-! Detecting bad scan events via cofinal partition frames. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open Filter

namespace Scope
variable {A : Type} [GeneralizedBooleanAlgebra A]
variable {μ : A → ℝ} {Ω : A} (s : Scope μ Ω)

lemma in_scan (k : s.R.Pick) :
    Tendsto (fun t => (t.1, s.mask k t)) s.R.U.f (Pane.scan μ Ω) := by
  intro B h
  change ∀ᶠ t in (s.N.prod s.V).f, (t.1, s.mask k t) ∈ B
  apply s.N.eventually_prod.mpr
  filter_upwards [(((Pane.scan_iff _ _).mp h).filter_mono s.late)] with n hn
  filter_upwards [(s.fine n).eventually <|
    (Mask.eventually_bits Ω).mp (Mask.eventually_lit.mp hn)] with p hp
  exact hp _ (s.cell_mem _) (s.cell_pos _)

private def onPart (Ω : A) : UFrame (Finpartition Ω) where
  ultra := Ultrafilter.of atBot


/-- A standard layout below a chosen sequence of refinement operations. -/
private def standard (add : Mask.Add μ) (nn : ∀ a, 0 ≤ μ a) (pos : 0 < μ Ω)
    (N : UFrame ℕ) (late : N.f ≤ atTop)
    (r : ℕ → Finpartition Ω → Finpartition Ω) (h : ∀ n p, r n p ≤ p) :
    Scope μ Ω where
  mass := add
  nonneg := nn
  pos := pos
  N := N
  late := late
  P := Finpartition Ω × ℕ
  V := (onPart Ω).prod UFrame.omega
  ci := inferInstance
  part n p := r n p.1
  fine n := tendsto_atBot_mono (fun p => h n p.1) <|
    ((onPart Ω).prodFst UFrame.omega).tendsto.mono_right <| Ultrafilter.of_le _

lemma exists' (add : Mask.Add μ) (nn : ∀ a, 0 ≤ μ a) (pos : 0 < μ Ω) :
    Nonempty (Scope μ Ω) :=
  ⟨standard add nn pos UFrame.omega UFrame.omega_le_atTop (fun _ => id) fun _ _ => le_rfl⟩

lemma scan_induction (add : Mask.Add μ) (nn : ∀ a, 0 ≤ μ a) (pos : 0 < μ Ω)
    {P : ℕ × A → Prop}
    (h : ∀ (s : Scope μ Ω) (k : s.R.Pick), ∀ᶠ t in s.R.U.f, P (t.1, s.mask k t)) :
    ∀ᶠ y in Pane.scan μ Ω, P y := by
  rw [Pane.scan_iff]
  apply Filter.mem_iff_ultrafilter.mpr
  intro u late
  let Q (n : ℕ) (p : Finpartition Ω) :=
    ∀ a ∈ p.parts, 0 < μ a → P (n,a)
  have test n p : ∃ q ≤ p, (Q n q → ∀ q' ≤ p, Q n q') := by
    by_cases hp : ∀ q' ≤ p, Q n q'
    · exact ⟨p,le_rfl, fun _ => hp⟩
    push Not at hp
    obtain ⟨q,lq,hq⟩ := hp
    exact ⟨q,lq,fun a => (hq a).elim⟩
  choose r hr tr using test
  let s := standard add nn pos ⟨u⟩ late r hr
  have good : ∀ᶠ (t : ℕ × s.P) in (s.N.prod s.V).f, ∀ a : s.R.M t, P (t.1, s.cell a) :=
    s.R.U.eventually_forall.mpr (h s)
  refine (s.N.eventually_prod.mp good).mono fun n hn => ?_
  obtain ⟨p,hp⟩ := hn.exists
  apply Mask.eventually_lit.mpr
  apply (Mask.eventually_bits Ω).mpr
  refine eventually_atBot.mpr ⟨p.1,tr n _ ?_⟩
  intro a ha hpos
  exact hp ⟨a, Finset.mem_filter.mpr ⟨ha,hpos⟩⟩

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
