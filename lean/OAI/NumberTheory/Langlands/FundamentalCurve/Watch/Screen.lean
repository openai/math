module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.WatchTerm

/-!
# Determination of markers

To recover one additional depth, amplify by a calibrating gauge.
In the amplified window that depth's mark can be trapped between
nearby marks via an ordinary range, so no longer counts as a marker.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Watch

open Filter Topology

/-- A rank system equipped with markers at depths. -/
structure Screen (C : Ac.{0}) where
  S : RankPP C
  mark (X : C) : ℝ → S.pred X
  continuous (X) : Continuous (mark X)

variable {C : Ac.{0}} {S T : Screen C} {X : C}

structure Amp (S : Screen C) (F : AF C C) (r : ℝ) where
  hom : S.S.Hom (S.S.pull F)
  mark (X t) : hom (S.mark X t) = S.mark (F X) t
  scale {X : C} (p : S.S.pred X) : S.S.len (hom p) = r * S.S.len p

abbrev TestTerm (X : C) := PPTerm (fun _ => ℝ) X

/-- Shared marker approximation on an amplification. -/
def Traps (S T : Screen C) : Prop :=
  ∀ a b : ℝ, a < b →
    ∃ (F : AF C C) (r : ℝ), 0 < r ∧ Nonempty (Amp S F r) ∧ Nonempty (Amp T F r) ∧
      ∀ X, ∃ (Y : C) (f : Mor Y (F X)),
        S.mark (F X) b ≤ S.S.map f ⊤ ∧ T.S.map f ⊤ ≤ T.mark (F X) a

namespace Screen

def see (S : Screen C) (t : TestTerm X) : S.S.pred X := t.eval (fun i => S.mark _ i)

def finiteMark (S : Screen C) (s : Finset ℝ) (X) (a : ℝ) : S.S.pred X :=
  if a ∈ s then S.mark X a else ⊤

def score (S : Screen C) (s : Finset ℝ) (t : TestTerm X) : ℝ :=
  S.S.len (t.eval (fun i => S.finiteMark s _ i))

theorem tendsto_score (S : Screen C) (t : TestTerm X) :
    Tendsto (fun s => S.score s t) atTop (𝓝 (S.S.len (S.see t))) := by
  refine (continuous_rk.tendsto _).comp (tendsto_eval t (S := S.S)
    (x := fun s {_} i => S.finiteMark s _ i) (y := fun i => S.mark _ i) ?_)
  intro X i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset ℝ)] with s h
  exact (ite_eq_left (Finset.singleton_subset_iff.mp h)).symm

theorem score_empty (S : Screen C) (t : TestTerm X) :
    S.score ∅ t = S.S.len ((replace (.id C) (W := fun _ => Empty) (fun _ => .top) t).eval Empty.elim) := by
  rw [eval_replace]
  unfold score
  simp only [PPTerm.eval,finiteMark,Finset.notMem_empty,↓reduceIte]

end Screen

theorem Traps.score [RangeAPI] (h : Traps S T) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ a : Arrow C, a.len S.S = c * a.len T.S) (s : Finset ℝ) (t : TestTerm X) :
    S.score s t ≤ c * T.score s t := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [S.score_empty,T.score_empty]
    obtain ⟨p,q,e⟩ := RangeAPI.formula
      (replace (.id C) (W := fun _ => Empty) (fun _ => .top) t)
    rw [e,e,ha,ha,mul_sub]
  | @insert a s _ ih =>
    let m (b : ℝ) X i := if i = a then S.mark X b else S.finiteMark s X i
    have e : Tendsto (fun b => S.S.len (t.eval (fun i => m b _ i)))
        (𝓝[>] a) (𝓝 (S.score (insert a s) t)) := by
      refine (continuous_rk.tendsto _).comp
        (tendsto_eval t (S := S.S) (x := fun b {_} i => m b _ i)
          (y := fun i => S.finiteMark (insert a s) _ i) ?_)
      intro X i
      by_cases hi : i = a
      · simpa [hi,m,Screen.finiteMark] using ((S.continuous X).tendsto a).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi a))
      · simp [m,hi,Screen.finiteMark]
    refine le_of_tendsto e ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    obtain ⟨F,r,hr,⟨A⟩,⟨B⟩,tr⟩ := h a b hb
    choose Y f lo hi using tr
    let p (X) (i : ℝ) : TestTerm (F X) := if i = a then .map (f X) .top else .var i
    let q := replace F (fun i => p _ i) t
    apply le_of_mul_le_mul_left _ hr
    calc
      _ ≤ S.score s q := by
        rw [← A.scale,eval_hom,Screen.score,eval_replace]
        refine rk_mono (eval_mono (S := S.S.pull F) t ?_)
        intro X i
        by_cases h' : i = a
        · simpa [p,m,h',A.mark] using lo X
        · simp only [p,m,h',↓reduceIte,PPTerm.eval,Screen.finiteMark]
          split <;> [rw [A.mark];rw [A.hom.app_top]]
      _ ≤ c * T.score s q := ih q
      _ ≤ _ := by
        rw [mul_left_comm r c]
        refine mul_le_mul_of_nonneg_left ?_ hc
        rw [Screen.score,Screen.score,← B.scale,eval_hom,eval_replace]
        refine rk_mono (eval_mono (S := T.S.pull F) t ?_)
        intro X i
        by_cases h' : i = a
        · simpa [p,h',B.mark,Screen.finiteMark] using hi X
        · simp only [p,h',↓reduceIte,PPTerm.eval,Screen.finiteMark,Finset.mem_insert,false_or]
          split <;> [rw [B.mark];rw [B.hom.app_top]]

theorem Traps.see [RangeAPI] (h : Traps S T) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ a : Arrow C, a.len S.S = c * a.len T.S) (t : TestTerm X) :
    S.S.len (S.see t) ≤ c * T.S.len (T.see t) :=
  le_of_tendsto_of_tendsto' (S.tendsto_score t)
    ((T.tendsto_score t).const_mul c) (fun s => h.score hc ha s t)

theorem Traps.see_eq [RangeAPI] (h : Traps S T) (k : Traps T S) {c : ℝ} (hc : 0 < c)
    (ha : ∀ a : Arrow C, a.len S.S = c * a.len T.S) (t : TestTerm X) :
    S.S.len (S.see t) = c * T.S.len (T.see t) :=
  le_antisymm (h.see hc.le ha t) <|
    (le_inv_mul_iff₀ hc).mp (k.see (inv_nonneg.mpr hc.le) (fun a => by
      rw [ha,inv_mul_cancel_left₀ hc.ne']) t)

end OAI.NumberTheory.Langlands.FundamentalCurve.Watch
