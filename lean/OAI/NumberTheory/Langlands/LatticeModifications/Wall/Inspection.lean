module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
public import OAI.NumberTheory.Langlands.AG.Rows
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Inspecting offers at proximal strata

Paper 4 (`force:ties`, insertion). Prices paid by the actual meter
are read using nearby arcs in a signature band. We specify what can
be read (the "inspection" may even take place on a joint space over
the wall, not just on the wall).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space

/-- Finite list of coordinates on an auxiliary charted space. -/
structure Inspection {k : Type} [Field k] (X : Space k) where
  space : Space k
  over : space ⟶ X
  charted : Charted space
  ι : Type
  finite : Finite ι
  coord : ι → {A : CommAlgCat.{0} k} → space A → A
  map (i) {A B} (φ : A ⟶ B) (x : space A) : φ (coord i x) = coord i (space.map φ x)

namespace Inspection
variable {k : Type} [Field k] {X : Space k}

def Near (w : Inspection X) (A : ValEnv k) (d : ℝ) (x y : w.space A.R) : Prop :=
  (∀ i, w.coord i x = w.coord i y ∨ d ≤ A.val (A.ι (w.coord i y - w.coord i x))) ∧
    ∀ {B} (φ : A.R ⟶ B),
      (∀ a : A.R, ¬ IsUnit a → φ a = 0) →
      w.space.map φ x = w.space.map φ y

end Inspection


namespace Bean
variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}
variable {B I : Type*} [LinearOrder I] (w : Bean X.param.Touch B I)

/-- Result of inspecting the stratum i near a reading z, with depth d. -/
def Stub (l : Lace X.special.gd B I) (q : Inspection X.space)
    (z : X.param.Touch) (a : q.space z.A.R) (i : I) (d : ℝ) : Prop :=
  ∃ a' : q.space z.A.R, q.Near z.A d a a' ∧
    ∃ p : (X.special.space.red (l.band i)).space z.A.R,
      let s := (X.special.space.red (l.band i)).ι.app p
      X.spIncl.app s = q.over.app a' ∧ point s ⊥ ∈ l.stratum i ∧
        ∀ b : B, w.x z b i = (l.stamp b i).price z.A p

/-- Inspection is supported with accuracy coefficient D. -/
def Exact (l : Lace X.special.gd B I) (q : Inspection X.space) (D : ℝ) : Prop :=
  ∀ (z : X.param.Touch), IsAlgClosed z.A.K →
    ∀ (a : q.space z.A.R), q.over.app a = z.x →
    ∀ (d : ℝ), 0 < d → ∀ n, D * d ≤ w.reach z n →
      (∀ b, w.x z b (w.F.idx n) ≤ d) →
      w.Stub l q z a (w.F.idx n) d

structure Inspects (l : Lace X.special.gd B I) : Prop extends w.Law where
  exact (q : Inspection X.space) : ∃ D : ℝ, 0 < D ∧ w.Exact l q D


variable {V : Type*} {w}
variable {l : Lace X.special.gd B I} {q : Inspection X.space} {D : ℝ}

lemma Exact.deliver (h : w.Exact l q D) (hD : 0 < D)
    (hw : w.Law)
    {T : V → I → ℝ} {ε P u : ℝ} (tr : w.Trial T ε P u)
    {C : ℝ} (ck : w.K ^ 2 ≤ C) (cp : D * C ≤ P)
    (z : X.param.Touch) (zK : IsAlgClosed z.A.K)
    (a : q.space z.A.R) (ha : q.over.app a = z.x)
    {y : V → I → ℝ} (hy : w.Between z u y)
    (n : w.Node) (i : I)
    (here : w.ready T P u z n (w.F.idx n))
    (range : (¬ w.F.idx n < i) → w.ready T P u z n i)
    (small : ∃ v, ∀ v', y v' (w.F.idx n) ≤ w.K * T v (w.F.idx n)) :
    ∃ d, (∀ v, C * T v i * u ≤ d) ∧
      (∀ v, C * T v (w.F.idx n) * u ≤ d) ∧ w.Stub l q z a (w.F.idx n) d := by
  obtain ⟨v,hv⟩ := small
  have through : w.ready T P u z n i := by
    by_cases lt : w.F.idx n < i
    · intro r
      have e : T r i ≤ T r (w.F.idx n) :=
        (le_mul_of_one_le_left (tr.hier.pos ..).le (by norm_num : (1:ℝ) ≤ 4)).trans
          (tr.hier.drop r lt)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e (tr.K_pos.trans tr.prec).le) tr.money.le).trans (here r)
    · exact range lt
  let d := w.reach z n / D
  have deep (j) (r : w.ready T P u z n j) (v') : C * T v' j * u ≤ d := by
    apply (le_div_iff₀' hD).mpr
    rw [← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cp (tr.hier.pos ..).le)
      tr.money.le).trans (r v')
  have pos : 0 < d :=
    (mul_pos (mul_pos ((sq_pos_of_pos tr.K_pos).trans_le ck) (tr.hier.pos ..)) tr.money).trans_le
      (deep i through v)
  refine ⟨d,deep i through,deep _ here,h z zK a ha d pos n
    (by unfold d; rw [mul_div_cancel₀ _ hD.ne']) ?_⟩
  intro b
  refine (hw.x_le hy b v _).trans (le_trans ?_ (deep _ here v))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ tr.money.le
  refine (mul_le_mul_of_nonneg_left (hv v) tr.K_pos.le).trans ?_
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right ck (tr.hier.pos ..).le

end Bean
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
