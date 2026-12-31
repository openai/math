module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Pivot
public import OAI.NumberTheory.Langlands.Panel.Session.Circuit.Pool.Variance
public import OAI.NumberTheory.Langlands.Panel.PanelLeft
import OAI.NumberTheory.Langlands.Panel.PanelNormalize
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.ArithmeticGeometry.Langlands.Word.Card
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Lab session setup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic


open Panel Real _root_.Filter ArithmeticGeometry.Langlands.Word
open scoped Topology

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Stock F E K}

namespace Canvas

variable (c : Canvas s)

abbrev Core :=
  (Inkpot K c.n s.R.ι × Addr K c.n c.num.y) ×
  (Inkpot K c.n Unit × Addr K c.n c.cyc.y)

abbrev Alphabet := c.Core × Blot s.c

private def full :=
  Classical.choice (c.showers.2.2 (c.Alphabet × Book.Pad c.Alphabet))

@[no_expose] def br : Bridge s.R s.k s.P c.p c.n c.Alphabet :=
  { c.full with B := { c.full.B with panel := c.full.B.panel.left } }

theorem sparse [BookAPI] (h : SparsePadding.{0}) : c.br.B.panel.Sparse :=
  sparse_left h c.full.B.panel

theorem large : 1 ≤ c.p.T := by linarith [c.showers.1.t,c.showers.1.T]

end Canvas

namespace Lab

open Analysis.Langlands ArithmeticGeometry.Langlands Combinatorics.Langlands

variable (l : Lab s)

abbrev Ω (j) := (l.can j).Alphabet
abbrev n (j) := (l.can j).n
abbrev p (j) := (l.can j).p
abbrev br (j) := (l.can j).br

def S : Session U l.Ω where
  b j := (l.br j).B
  size := Eventually.of_forall fun j => by
    have h := ((abs_le.mp (l.br j).size).2).trans (l.can j).showers.1.small
    linarith

theorem rate (j) : (l.S.P j).rate = (l.p j).T⁻¹ := (l.br j).rate

theorem sparse [BookAPI] (h : SparsePadding.{0}) (j) : (l.S.P j).Sparse :=
  (l.can j).sparse h

theorem tLarge (j) : 1 ≤ (l.p j).T := (l.can j).large

def w : l.S.Circuit where
  c j := (l.br j).c
  good := Eventually.of_forall fun j => (l.br j).good
  rate := by
    have h : Huge (U.cls fun j => (l.p j).t) := l.rush.t
    change Tendsto (fun j => (l.br j).c.tax * (l.br j).c.fee) U.f _
    simp only [Bridge.tax,Bridge.fee,Pace.gauge,Incidence.Scale.ε]
    apply U.infinitesimal_cls_iff.mp
    growth unfold [Pace.J,Pace.R] [h]

theorem burst : l.w.Burst := by
  constructor
  · exact Eventually.of_forall fun j => by rw [l.rate]; have := l.tLarge j; positivity
  intro r hr
  change Tendsto (fun j => (l.br j).c.tax * Real.exp (-r / (l.S.P j).rate)) U.f _
  simp only [Bridge.tax,l.rate]
  apply U.infinitesimal_cls_iff.mp
  growth unfold [Pace.J,Pace.R] [l.rush.T,l.rush.t,l.rush.tT,hr]

theorem size : Tendsto (fun j => len _ (l.S.X j)) U.f (𝓝 1) := by
  have ub : Tendsto (fun j => (l.p j).gauge.ε) U.f (𝓝 0) := by
    apply U.infinitesimal_cls_iff.mp
    simp only [Pace.gauge,Incidence.Scale.ε]
    growth unfold [Pace.R] [l.rush.t]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (l.br j).size) ub

theorem mass : l.S.mass = 1 := l.S.mass_eq l.size

theorem log_card_word (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (m : ℕ) :
    log (Nat.card (Word K m)) = m * (absDegree K * log (resChar K).val) := by
  rw [Nat.card_eq_fintype_card,Word.card,Nat.cast_pow,log_pow,Nat.cast_mul,mul_assoc]

private def Fits (A : ℕ → Type) : Prop :=
  ∃ b, ∀ j, (l.S.P j).rate * log (Nat.card (A j)) ≤ b

private theorem Fits.prod {l : Lab s} {A D : ℕ → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (a : l.Fits A) (b : l.Fits D) : l.Fits (fun j => A j × D j) := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  simp only [Fits,log_card_prod,mul_add]
  exact ⟨_,fun j => add_le_add (ha j) (hb j)⟩

private theorem Fits.fun {l : Lab s} {A : ℕ → Type}
    {ι : Type} [Finite ι] [∀ i, Finite (A i)]
    (a : l.Fits A) : l.Fits (fun j => ι → A j) := by
  obtain ⟨B,h⟩ := a
  refine ⟨Nat.card ι * B, fun j => ?_⟩
  rw [Nat.card_fun,Nat.cast_pow,log_pow,mul_left_comm]
  gcongr
  exact h j

private theorem fits_word {m : ℕ → ℕ} (hm : ∀ j, m j ≤ l.n j) :
    l.Fits (fun j => Word K (m j)) := by
  refine ⟨s.C * (absDegree K * log (resChar K).val), fun j => ?_⟩
  rw [l.rate,log_card_word,←mul_assoc]
  gcongr
  · rw [inv_mul_le_iff₀ (by have := l.tLarge j; linarith),mul_comm]
    exact (Nat.cast_le.mpr (hm j)).trans (l.can j).cost

theorem small : ∃ b, ∀ j, (l.S.P j).rate * log (Nat.card (l.Ω j)) ≤ b := by
  refine (((l.fits_word (fun _ => le_rfl)).fun.fun.prod
    (l.fits_word (fun _ => Nat.sub_le ..)).fun).prod
    ((l.fits_word (fun _ => le_rfl)).fun.fun.prod
    (l.fits_word (fun _ => Nat.sub_le ..)).fun)).prod ?_
  refine ⟨log (Nat.card (Blot s.c)),fun j => ?_⟩
  rw [l.rate]
  exact mul_le_of_le_one_left (log_nonneg (by exact_mod_cast Nat.card_pos (α:=Blot s.c)))
    (inv_le_one_of_one_le₀ (l.tLarge _))

def total : l.S.Register l.Ω where
  e _ := .plain _
  bounded := l.small.imp fun _ => Eventually.of_forall

def register {A : ℕ → Type} [∀ i, Nonempty (A i)]
    (e : ∀ j, Exhibit (A j) (l.Ω j)) : l.S.Register A where
  e := e
  bounded := (l.total.sub e).bounded

variable {I : ℕ → Type}

theorem calm {r : ∀ j, I j → Reading (l.Ω j)} :
    l.S.Calm (fun j i => (r j i).point) := by
  simpa only [total,Exhibit.put_plain] using l.total.calm_point (x:=r)

theorem calm_neg {r : ∀ j, I j → Reading (l.Ω j)} :
    l.S.Calm (fun j i => (r j i).negPoint) := by
  simpa only [total,Exhibit.put_plain] using l.total.calm_negPoint (x:=r)

end Lab

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
