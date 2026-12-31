module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Hail
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence
import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Thaw.Frame.Thaw
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom

/-!
# Pressure extension from rational velocity

At fixed aperture/color, the rates vary continuously.
Pass full View data by the one-sided Thaw argument, keeping the
lattice family itself at target velocity (not a surrogate
lattice, such as an extension chosen only for its charges).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Filter _root_.Topology
open Supply Mandate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y} {j : ℚ} {x : Col → ℚ}

/-- Contact law, keeping the aperture variable real. In
particular at rational apertures it agrees definitionally with
`rate`. -/
def flake (P : Site l y) (x : Col → ℚ) (v : ℝ) : ℝ :=
  S.clock.contact P.s.w (S.clock.signed (S.clock.span (P.polar P.F (fun i => (x i : ℝ))))) v

private lemma fresh : Continuous (flake P x) := by
  unfold flake ClockData.contact ClockData.contactRed
  fun_prop

private lemma fall (g : P.Good) (x : Col → ℚ) (i : ℝ) :
    ContinuousAt (fun w => flake (P.drive w) x i) P.s.w :=
  S.clock.contact_speed_cont g.sane.native.pos
    (S.clock.signed (S.clock.span (P.polar P.F (fun i => (x i : ℝ))))) i

private lemma trail {R : (S.clock.Panel → ℝ) → Prop}
    (h : ∀ᶠ w in 𝓝 P.s.w, (P.drive w).s.Rational → R w) :
    ∃ v : ℕ → S.clock.Panel → ℝ, Tendsto v atTop (𝓝 P.s.w) ∧
      (∀ n, v n ≤ P.s.w) ∧ ∀ n, R (v n) := by
  obtain ⟨w,lim,lt,rat⟩ := rat_ascenders P.s.w
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually h)
  exact ⟨fun n => w (n+N), lim.comp (tendsto_add_atTop_nat N),
    fun _ i => (lt _ i).le, fun n => hN (n+N) (Nat.le_add_left _ _) (rat _)⟩

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ] [RankCC Λ]
  {A : Type*} [GeneralizedBooleanAlgebra A]

lemma halo (P : Site l y) (g : P.Good) (x : Col → ℚ) (j : ℚ) (hj : 0 < j)
    (k : ℝ) (M : Λ) (L : (S.clock.Panel → ℝ) → A → ℝ → ℝ → Λ) (μ : A → ℝ)
    (near : ∀ᶠ w in 𝓝 P.s.w, (P.drive w).s.Rational →
      ∃ b : Pane.Law, b.ok j ∧ Pane.View M (L w) μ b ∧
        ∀ i, b.ok i → b.B i = k * flake (P.drive w) x i)
    (dilate : ∀ (w w' : S.clock.Panel → ℝ) (f : ℝ), 1 ≤ f → w ≤ f • w' → ∀ m i t, 0 ≤ i → 0 ≤ t →
      L w m i t ≤ L w' m (i / f) (f * t)) :
    ∃ b : Pane.Law, b.ok j ∧ Pane.View M (L P.s.w) μ b ∧ b.B j = k * rate P j x := by
  obtain ⟨v,lim,le,ch⟩ := trail near
  choose b ok view law using ch
  suffices hp : Nonempty (Pane.Thaw.Frame M (L P.s.w) μ j (fun i => k * flake P x i)) by
    obtain ⟨p⟩ := hp
    exact ⟨p.law,p.law.ok_max,p.thaw,rfl⟩
  refine ⟨⟨Rat.cast_pos.mpr hj, (continuous_const.mul fresh).continuousOn,
    fun n => L (v n), b, ok, view, ?_, ?_, ?_⟩⟩
  · intro i hi
    exact (tendsto_const_nhds.mul ((fall g x i).tendsto.comp lim)).congr
      fun n => (law n i ⟨hi.1,hi.2.trans (ok n).2⟩).symm
  · intro n m i t hi ht
    simpa using dilate (v n) P.s.w 1 le_rfl (by simpa using le n) m i t hi ht
  · intro f hf
    have hs : ∀ᶠ n in atTop, ∀ a, P.s.w a < f * v n a :=
      eventually_all.mpr fun a => (tendsto_const_nhds.mul (tendsto_pi_nhds.mp lim a)).eventually
        (lt_mem_nhds (lt_mul_of_one_lt_left (g.sane.native.pos a) hf))
    exact hs.mono fun n hn => dilate P.s.w (v n) f hf.le (fun a => (hn a).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
