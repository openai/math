module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Vault
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Panel.PanelNormalize

/-!
# Lane contradiction from a fixed arithmetic vault
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField Word RankMotion

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows (AbsGal ℚ) K) (S : Slate E)
variable {m : ℕ}

@[expose] public section

/-- Finite scalar obligations. μ is chart parameter (≥halo of lane parameter). -/
structure Show (m : ℕ) (H α μ d T q l : ℝ) where
  N : ℕ
  n : ℕ
  t : Tempo
  U : ℝ
  r : ℝ
  r_pos : 0 < r
  unit : r * log (Nat.card (Digit N)) = 1
  pos : 0 < N
  b : ℕ
  room : exp (H * (1 + 200*q)) * N ≤ c.base ^ b
  depth : b ≤ n
  deep : 1 ≤ n
  rd : d * (n+1 : ℝ) ≤ T ^ (2:ℝ)
  δ : ℝ
  playable : Playable c R m n N T q l δ t
  faithful : Fidelity m H α μ T q l U t
  afforded : ∃ B a A W,
    r * log (Nat.card (Stop R m n N)) ≤ A^2 ∧
    Budget c R B b m 0 r T q l a A W δ (bill c m * r)

def Setup (C T q l : ℝ) : Prop :=
  C ≤ T ∧ C * log T ≤ q ∧ C*q ≤ T ∧ 0 ≤ l ∧ l ≤ T/2 - 100*q

def Curtains : Prop :=
  ∀ (H α d : ℝ), |α| + 2 ≤ H →
    ∃ m : ℕ, 0 < m ∧ ∀ μ : ℝ, 1 ≤ μ → ∃ C : ℝ,
      ∀ T q l : ℝ, Setup C T q l → Nonempty (Show c R m H α μ d T q l)

def Blowing (a : FinPlace ℚ → ℂ) (α : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ ν : ℝ, 1 ≤ ν ∧
    ∀ C : ℝ, 2 ≤ C → ∃ T q l, Setup C T q l ∧ Nonempty (Lanes α a k ν T q l)

end

private lemma smaller {C D T q l} (g : Setup C T q l) (hi : 2 ≤ C) (d : D ≤ C) :
    0 ≤ q ∧ Setup D T q l := by
  obtain ⟨ct,s,b,h⟩ := g
  have log : 0 ≤ log T := log_nonneg (by linarith)
  have z : 0 ≤ q := le_trans (mul_nonneg (by linarith) log) s
  exact ⟨z,d.trans ct,(mul_le_mul_of_nonneg_right d log).trans s,
    (mul_le_mul_of_nonneg_right d z).trans b,h⟩

variable {c R S}
variable {a : FinPlace ℚ → ℂ} {H α : ℝ} {bad : Set (FinPlace ℚ)}

public theorem encore [Panel.EvalAPI] [Panel.BookAPI] [PairStair]
    (mirror : CP.Mirrored) (pad : SparsePadding.{0}) (walk : WalkTheorem)
    (chart : ChartTheorem)
    (scalar : Curtains c R)
    (V : Vault c R S bad α a H) (fin : bad.Finite)
    (tower : CP.Tower R bad) (blow : Blowing a α) : False := by
  obtain ⟨m, mpos, plan⟩ := scalar H α tower.factor V.high
  obtain ⟨ν, hν, peak⟩ := blow (m^2) (by positivity)
  let μ := halo m ν
  have hμ : 1 ≤ μ := by unfold μ halo spanHalf; linarith [Nat.cast_nonneg (α:=ℝ) (m^2)]
  obtain ⟨A, play⟩ := plan μ hμ
  obtain ⟨B, hi, place⟩ := chart (tower.field 1) bad (m^2) μ fin (by positivity) hμ
  have high : 2 ≤ max A B := hi.trans (le_max_right ..)
  obtain ⟨T,q,l,good,⟨lanes⟩⟩ := peak _ high
  obtain ⟨s⟩ := play T q l (smaller good high (le_max_left ..)).2
  obtain ⟨hq,t,p,w,f,g⟩ := smaller good high (le_max_right ..)
  let Ω := Stop R m s.n s.N
  have : NeZero s.N := ⟨s.pos.ne'⟩
  obtain ⟨O,⟨P⟩⟩ := place T q l t p w f g (tower.field s.n) (tower.mono s.deep)
    ⟨tower.unram _,(tower.rd _).trans s.rd⟩
    (Ω × Book.Pad Ω) s.r s.r_pos
  have rate : O.panel.left.rate = s.r := O.rate_eq
  obtain ⟨step⟩ := cue P lanes V hμ hq s.faithful (tower.covers _) le_rfl
  obtain ⟨view⟩ := view_exists V (tower.mono s.deep) (tower.covers _) (tower.covers 1) s.room
  obtain ⟨walk⟩ := beat s.playable step walk O.panel.left.rate_nonneg
  have h := s.afforded
  rw [← rate] at h
  obtain ⟨_,_,_,_,bound,bud⟩ := h
  exact impossible P O.panel.left view walk bud s.depth (mirror _) O.len_X
    (O.panel.sparse_left pad) (by rw [rate]; exact s.unit) bound

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
