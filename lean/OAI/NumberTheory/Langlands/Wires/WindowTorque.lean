module

public import OAI.NumberTheory.Langlands.Wires.Window
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Wires.WindowPeriod
import OAI.NumberTheory.Langlands.PriceRay
public import OAI.NumberTheory.Langlands.Heart
import OAI.NumberTheory.Langlands.Price.Torque
import OAI.NumberTheory.Langlands.Wires.WindowLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Heart realization via turning

Given a realization of full windows in a narrow heart band,
we can test existence of an exact extension (from these projective
generators) on the cost of short panes: as we turn the heart
slightly, their presentations should satisfy the expected complex
charge constraint as an **upper bound on imaginary parts**.

Method: extend right exact, then slice to propagate this bound to
all modules. Turns into equality by covering. Then by turning
we get the exact charge (supporting sine determines charge vector).
This is enough for exactness.

See `Wires.torque`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open CategoryTheory.Langlands

open Depths Win
open scoped Ac
open Filter Topology

variable {N C : Ac.{0}} [Abel C] [Depths C] [Measured C]
    (W : Wires N C) {w : ℝ}
    {D : TriCat.{0}} (P : Price D)
    (T : GeneratorMap (W.panel w).obj D.ac)

public structure TorqueTest (z : ℂ) (p : ℝ) : Prop where
  heart (X) : P.Ioc p (p+1) (D.unpack (T.obj X))
  charge (X) : P.Z (D.unpack (T.obj X)) = len _ (W.panel w X) • z
  short (δ : ℝ) : 0 < δ → ∃ d, ∃ h : d ≤ w, 0 < d ∧ d ≤ δ ∧
    ∀ Y, ∃ X, ∃ f : Mor (W.panel w X) (W.panel w Y),
      ExactA f (W.paneDown le_rfl h Y) ∧
      ∀ ⦃A : D⦄ ⦃g⦄, D.tri (T.map f).untri (Z := A) g →
        P.r p A ≤ turnIm p z * len _ (W.pane h Y)


variable {W P T} {p : ℝ} {z : ℂ}

open _root_.CategoryTheory in
private lemma presentation
    (F : AF (Win C w) (P.heart p)) (hF : F.RightExact)
    (e : T.Agrees (F.seq (P.heartIncl p)))
    {X Y : N} {M : Win C w} {f : Mor (W.panel w X) (W.panel w Y)}
    {g : Mor _ M} (s : ExactA f g) (h : g.Epic)
    {A : D} {m} (t : D.tri (T.map f).untri (Z := A) m) :
    P.Z (P.piece p (p+1) A) = P.Z (F M).1 := by
  obtain ⟨s', h'⟩ := hF s h
  let a : D.unpack (T.obj X) ≅ (F (W.panel w X)).1 := (e.iso X).untri
  let b : D.unpack (T.obj Y) ≅ (F (W.panel w Y)).1 := (e.iso Y).untri
  exact Price.Z_cok s' h' (t.of_iso a b (.refl _)
    (g' := b.inv ≫ m) (e.natural f) (by simp))


variable [W.Rich]


private lemma equal {a : ℝ} (hw : 0 < w) {r : Win C w → ℝ}
    (hn : ∀ X, 0 ≤ r X) (hs : Subadd r)
    (he : ∀ ⦃X Y⦄ ⦃f : Mor X Y⦄, f.Epic → r Y ≤ r X)
    (full : ∀ X, r (W.panel w X) = a * len _ (W.panel w X))
    (test : ∀ δ : ℝ, 0 < δ → ∃ d, ∃ h : d ≤ w, 0 < d ∧ d ≤ δ ∧
      ∀ X, r (W.pane h X) ≤ a * len _ (W.pane h X))
    (M) :
    r M = a * len _ M := by
  obtain ⟨X, hX⟩ := W.has_rank 1 zero_le_one
  have hx := full X
  rw [W.len_pane, max_eq_left hw.le, hX, mul_one] at hx
  have ha := nonneg_of_mul_nonneg_left ((hn _).trans_eq hx) hw
  have upper := W.slice_bound ha (le_refl 0) hs
    (fun _ _ _ _ _ s ↦ by simpa using he s.epic) test
  refine le_antisymm (upper M) ?_
  obtain ⟨Y, g, hg⟩ := W.panel_covers w M
  have s : ShortExactA g.ker.incl g := ⟨g.ker.incl_monic, g.exact_ker, hg⟩
  have h := hs s
  rw [full, (len _).add s] at h
  linarith only [h, upper g.ker.obj]

private lemma TorqueTest.half (hw : 0 < w) (test : W.TorqueTest P T z p) :
    ∃ F : AF (Win C w) (P.heart p), F.RightExact ∧
      Nonempty (T.Agrees (F.seq (P.heartIncl p))) ∧
      ∀ M, P.sine p (F M) = turnIm p z * len _ M := by
  let S : GeneratorMap (W.panel w).obj (P.heart p) := {
    obj X := ⟨_, test.heart X⟩
    map f := .heart (T.map f).untri
    map_aid := T.map_aid
    map_seq := T.map_seq
    map_add := T.map_add
  }
  obtain ⟨F, hF, ⟨e⟩⟩ := S.extend_right (W.panel_covers w) (W.panel_projective w)
  let j : T.Agrees (F.seq (P.heartIncl p)) := {
    iso X := (P.heartIncl p).iso (e.iso X)
    natural := e.natural
  }
  refine ⟨F, hF, ⟨j⟩, ?_⟩
  apply equal (W := W) hw (r := fun M ↦ P.sine p (F M)) (fun _ ↦ (P.sine p).nonneg _)
  · intro _ _ _ _ _ s
    obtain ⟨t, _⟩ := hF s.exact s.epic
    dsimp only
    rw [← (P.sine p).rk_add t]
    exact add_le_add ((P.sine p).rk_le_src _) ((P.sine p).rk_le_tgt _)
  · intro _ _ f h
    exact (P.sine p).epic_le (hF f.exact_ker h).2
  · intro X
    rw [← (P.sine p).iso (e.iso X), P.sine_apply]
    change turnIm p (P.Z (D.unpack (T.obj X))) = _
    rw [test.charge, turnIm_smul, mul_comm]
  · intro δ hδ
    obtain ⟨d, h, hd, hsmall, l⟩ := test.short δ hδ
    refine ⟨d, h, hd, hsmall, fun Y ↦ ?_⟩
    obtain ⟨X, f, s, k⟩ := l Y
    obtain ⟨A, _, t⟩ := D.cone (T.map f).untri
    rw [P.sine_apply, ← presentation F hF j s (W.paneDown_epic _ _ _) t]
    exact k t

public theorem torque (W : Wires N C) [W.Rich]
    {T : GeneratorMap (W.panel w).obj D.ac} (hw : 0 < w)
    (test : ∀ᶠ q in 𝓝 p, W.TorqueTest P T z q) :
    ∃ F : AF (Win C w) (P.heart p), F.Exact ∧
      Nonempty (T.Agrees (F.seq (P.heartIncl p))) ∧
      ∀ M, P.Z (F M).1 = len _ M • z := by
  obtain ⟨F, hF, ⟨e⟩, lenF⟩ := test.self_of_nhds.half hw
  have zF (M) : P.Z (F M).1 = len _ M • z := by
    obtain ⟨Y, g, hg⟩ := W.panel_covers w M
    obtain ⟨X, f, s⟩ := (W.panel_covers w).rel g
    obtain ⟨A, _, t⟩ := D.cone (T.map f).untri
    rw [← presentation F hF e s hg t]
    apply P.torque
    · rw [Price.r, presentation F hF e s hg t, ← P.sine_apply, lenF, turnIm_smul, mul_comm]
    filter_upwards [test] with q h
    obtain ⟨G, hG, ⟨j⟩, lenG⟩ := h.half hw
    rw [Price.r, presentation G hG j s hg t, ← P.sine_apply, lenG, turnIm_smul, mul_comm]
  refine ⟨F, ?_, ⟨e⟩, zF⟩
  intro _ _ _ _ _ s
  obtain ⟨t, h⟩ := hF s.exact s.epic
  exact Price.short_of_charge t h (by rw [zF, zF, zF, (len _).add s, add_smul])


variable (W) (Q : Cuts D) (L : Win C w → D)
    (h : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
        ShortExactA f g → D.ext (L X) (L Y) (L Z))

include h

public theorem window_high (coarse : ∃ a, ∀ M, Q.High a (L M))
    (gen : ∀ X, Q.High p (L (W.panel w X))) (M) : Q.High p (L M) := by
  obtain ⟨a, ha⟩ := coarse
  obtain ⟨n, hn⟩ := exists_nat_gt (p-a)
  induction n generalizing p M with
  | zero => exact Q.high_mono (ha M) (by rw [Nat.cast_zero] at hn; linarith)
  | succ n ih =>
    obtain ⟨X, f, hf⟩ := W.panel_covers w M
    have s : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, hf⟩
    apply Q.high_right (q := p-1) (h s) (gen _) _ (by linarith)
    apply ih (fun Y ↦ Q.high_mono (gen Y) (by linarith))
    rw [Nat.cast_succ] at hn
    linarith

public theorem window_low (coarse : ∃ a, ∀ M, Q.Low a (L M))
    (gen : ∀ X, Q.Low p (L (W.panel w X))) (M) : Q.Low p (L M) := by
  obtain ⟨a, ha⟩ := coarse
  obtain ⟨n, hn⟩ := exists_nat_gt (a-p)
  induction n generalizing p M with
  | zero => exact Q.low_mono (ha M) (by rw [Nat.cast_zero] at hn; linarith)
  | succ n ih =>
    obtain ⟨X, f, hf⟩ := W.panel_cocovers M
    have s : ShortExactA f f.range.proj := ⟨hf, f.exact_range, f.range.proj_epic⟩
    apply Q.low_left (q := p+1) (h s) (gen _) _ le_rfl
    apply ih (fun Y ↦ Q.low_mono (gen Y) (by linarith))
    rw [Nat.cast_succ] at hn
    linarith

public theorem window_ge (coarse : ∃ a, ∀ M, Q.Ge a (L M))
    (gen : ∀ X, Q.Ge p (L (W.panel w X))) (M) : Q.Ge p (L M) := by
  obtain ⟨a, ha⟩ := coarse
  intro q hq
  exact W.window_high Q L h ⟨a-1, fun Y ↦ ha Y (by linarith)⟩ (fun X ↦ gen X hq) M

end OAI.NumberTheory.Langlands.Wires
