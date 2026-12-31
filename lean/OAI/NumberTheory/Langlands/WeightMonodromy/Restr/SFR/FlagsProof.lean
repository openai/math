module

import OAI.NumberTheory.Langlands.AcProjectors
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.FlagsAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Console.ConsoleMeasure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.ConsoleAtoms
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Gram
import OAI.NumberTheory.Langlands.Dot
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Assemble page flags.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

open MeasureTheory TopologicalSpace

variable {Ω : Type} {r n : ℕ}

def page (p : Encoding Ω r n) : Page Ω (Fin n) :=
  ⟨fun _ => Fin r, p⟩

theorem glued {p q : Encoding Ω r n} {x y} (h : Glued p q x y) :
    (page p).point x = (page q).point y := by
  refine BookPoint.ext (funext (fun t => ?_))
  -- Setoid equality on the two partitions.
  change (Setoid.ker (fun a (i : {i // t ≤ x i}) => p a i.val)) =
    Setoid.ker (fun a (i : {i // t ≤ y i}) => q a i.val)
  ext a b
  simp [Setoid.ker_def, funext_iff, Subtype.forall, h t a b]

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
  (P : Panel Ω C D)

theorem dot_page (p : Encoding Ω r n) (hr : P.rate * Real.log r = 1)
    (x y) : P.rate * (page p).dot x y = dot x y := by
  simp [Page.dot, Page.weight, page, dot, Finset.mul_sum, ← mul_assoc, hr]

structure Board (p : Encoding Ω r n) where
  W : Console P.J
  gate : (Fin n → ℝ) → ℝ → Clopens W.S
  op (x t) : W.op (gate x t) = P.proj (page p) x t

theorem make (p : Encoding Ω r n) : Nonempty (Board P p) := by
  let f := P.proj (page p)
  let T := {u | ∃ x t, u = f x t}
  have hi : ∀ u ∈ T, u.seq u = u := by
    rintro _ ⟨x,t,rfl⟩
    exact AT.ext (fun _ => P.laws.idem ..)
  have hc : ∀ u ∈ T, ∀ v ∈ T, u.seq v = v.seq u := by
    rintro _ ⟨x,t,rfl⟩ _ ⟨y,s,rfl⟩
    exact AT.ext (fun _ => P.laws.comm ..)
  obtain ⟨W,h⟩ := Console.create T hi hc
  choose gate e using show ∀ x t, ∃ U, W.op U = f x t from fun x t => h ⟨x,t,rfl⟩
  exact ⟨⟨W,gate,e⟩⟩

namespace Board

variable {P} {p : Encoding Ω r n} (B : Board P p)

theorem anti (x) : Antitone (B.gate x) := by
  intro s t h
  apply inf_eq_left.mp
  apply B.W.inj
  rw [B.W.op_inf, B.op, B.op]
  exact AT.ext (P.laws.lower _ _ rfl h)

theorem gram (hr : P.rate * Real.log r = 1) (X : C) (hne : 0 < len C X)
    (μ : Measure B.W.S) [IsProbabilityMeasure μ]
    (hm : ∀ U : Clopens B.W.S,
      (len D).rk ((B.W.op U).app X) = len C X * μ.real U) :
    Gram μ (fun x t => B.gate x t) := by
  refine ⟨fun x _ _ h => B.anti x h, fun x t => B.W.measurableSet _, ?_, ?_⟩
  · intro x t
    rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ProbabilityTheory.gaussianReal ..)]
    congr 1
    apply mul_left_cancel₀ hne.ne'
    rw [← hm, B.op, P.rank_proj, Page.gauss, dot_page P p hr]
  · intro x y
    obtain ⟨ν,hprob,h2,hu⟩ := P.rank_pair (page p) x y
    refine ⟨ν,hprob,h2.trans (dot_page P p hr _ _), fun s t => ?_⟩
    rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
    congr 1
    apply mul_left_cancel₀ hne.ne'
    rw [← Clopens.coe_inf, ← hm, B.W.op_inf, B.op, B.op]
    exact hu s t X

def event (x : Fin n → ℝ) (t : ℝ) : Clopens B.W.S :=
  (B.gate x (Gram.back x t))ᶜ

theorem kernel (x t) (X) :
    ((B.W.op (B.event x t)).app X).ker =
      ((P.proj (page p) x (Gram.back x t)).app X).range := by
  rw [event, B.W.op_compl, B.op, AT.sub_app, AT.id_app]
  exact Mor.Idem.ker_compl (P.laws.idem ..)

theorem gaussian (hr : P.rate * Real.log r = 1) (X : C)
    {k : ℕ} (x : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (e : Fin k → Bool) :
    (len D).rk ((B.W.op (B.W.cell (fun i => B.event (x i) (t i)) e)).app X) =
      len C X * (normal n).real {z | ∀ i, t i ≤ dot z (x i) ↔ e i = true} := by
  rcases ((len C).nonneg X).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact le_antisymm (le_trans ((len D).rk_le_src _) (by rw [P.len_J, ← h]))
      ((len D).rk_nonneg _)
  obtain ⟨μ,inst,hm⟩ := B.W.probability X (by rwa [P.len_J])
  simp only [P.len_J] at hm
  obtain ⟨Z,m,l,ev⟩ := (B.gram hr X h μ hm).law
  have ms : MeasurableSet {z | ∀ i, t i ≤ dot z (x i) ↔ e i = true} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have mi : MeasurableSet {z | t i ≤ dot z (x i)} :=
      measurableSet_le measurable_const (by unfold dot; fun_prop)
    cases e i
    · simp only [Bool.false_eq_true, iff_false]; exact mi.compl
    · simpa using mi
  rw [hm, ← l, measureReal_def, measureReal_def, Measure.map_apply m ms]
  congr 2
  apply measure_congr
  filter_upwards [ae_all_iff.mpr (fun i => ev (x i) (t i))] with z hz
  refine propext ((B.W.mem_cell _ e z).trans ?_)
  exact forall_congr' fun i => iff_congr (hz i) Iff.rfl

end Board

public theorem flagsAPI : FlagsAPI := by
  intro C D _ _ _ _ Ω _ _ r n P hr
  let B (p : Encoding Ω r n) := (make P p).some
  let F : Flags Ω r n C D := {
    J := P.J
    cut p x t := (B p).W.op ((B p).event x t)
    atom p x t e := (B p).W.op ((B p).W.cell (fun i => (B p).event (x i) (t i)) e)
  }
  refine ⟨F, P.exactJ, P.len_J, fun p x t => ?_, fun p x t => ?_, ?_, ?_, ?_, ?_⟩
  · exact Flags.summand P.exactJ _ ((B p).W.idem _)
  · change Flags.Summand (AT.id P.J - (B p).W.op ((B p).event x t))
    rw [← Console.op_compl]
    exact Flags.summand P.exactJ _ ((B p).W.idem _)
  · intro p q x y s t h hst X
    have e := glued h
    have g : dot x x = dot y y := by
      rw [← dot_page P p hr x, ← dot_page P q hr y, ← Page.energy_point, ← Page.energy_point, e]
    change (((B p).W.op ((B p).event x s)).app X).ker ≤
      (((B q).W.op ((B q).event y t)).app X).ker
    rw [Board.kernel, Board.kernel]
    exact le_trans (le_of_eq (congrArg Mor.range
      (P.laws.lower _ _ e (Gram.back_anti g hst) X).symm)) (Mor.range_seq_le ..)

  · intro k p x t
    let W := (B p).W
    let U i := (B p).event (x i) (t i)
    exact ⟨fun e => Flags.summand P.exactJ _ (W.idem (W.cell U e)),
      fun _ _ h => W.disjoint _ _ (W.cell_disjoint U h), W.full U, W.sum_event U⟩
  · intro k l p x t i e
    exact (B p).W.refine_cell (fun j => (B p).event (x j) (t j)) i e
  · intro k p x t e X
    exact (B p).gaussian hr X x t e

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
