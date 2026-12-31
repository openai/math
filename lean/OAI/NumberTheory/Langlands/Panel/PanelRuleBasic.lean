module

public import OAI.NumberTheory.Langlands.PanelRule
public import OAI.NumberTheory.Langlands.AcProjectors
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Calculus of panel actions

Includes assembly of a panel from the generator/price presentation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Panel

open scoped Ac
open MeasureTheory

variable {Ω : Type} {C D : Ac} {F : AF C D} {L : Law Ω} {w : Word Ω} {r : ℝ}

theorem Law.Prices.bounds (h : L.Prices w r) : 0 ≤ r ∧ r ≤ 1 := by
  induction h with
  | single =>
    unfold Page.gauss
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  | pair p x y =>
    let := L.prob p x y
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  | compl _ ih => exact ⟨sub_nonneg.mpr ih.2, sub_le_self _ ih.1⟩

namespace Action

@[simp] theorem eval_proj (q : Action Ω F) {ι : Type} [Fintype ι] (p : Page Ω ι)
    (x : ι → ℝ) (t : ℝ) :
    q.eval (.proj p x t) = q (.proj p x t) := rfl

@[simp] theorem eval_gate (q : Action Ω F) (e : Equiv.Perm Ω) :
    q.eval (.gate e) = q (.gate e) := rfl

variable {q : Action Ω F}

theorem Algebraic.idem_proj (hq : q.Algebraic) {ι : Type} [Fintype ι]
    (p : Page Ω ι) (x : ι → ℝ) (t : ℝ) (X) :
    ((q (.proj p x t)).app X).Idem :=
  hq (.idem p x t) X

theorem Algebraic.idem (hq : q.Algebraic) (h : L.Prices w r) (X) :
    ((q.eval w).app X).Idem := by
  induction h with
  | single => exact hq.idem_proj ..
  | pair p x y s t =>
    exact (hq.idem_proj p x s X).seq (hq.idem_proj p y t X) (hq (.comm p x y s t) X)
  | compl _ ih => simpa using ih.compl

theorem Algebraic.gate_seq (hq : q.Algebraic) {e e' : Equiv.Perm Ω}
    (h : e * e' = 1) (X : C) :
    (q (.gate e)).app X ≫ₐ (q (.gate e')).app X = aid _ := by
  refine (hq (.gate_mul e e') X).symm.trans ?_
  rw [h]
  exact hq .gate_one X

@[instance_reducible]
def ops (q : Action Ω F) (hq : q.Algebraic) : PanelOps Ω C D where
  J := F
  proj p x t := q (.proj p x t)
  gate e :=
    { app := fun X =>
        ⟨(q (.gate e)).app X, (q (.gate e⁻¹)).app X,
          hq.gate_seq (mul_inv_cancel e) X, hq.gate_seq (inv_mul_cancel e) X⟩
      natural := (q (.gate e)).natural }

theorem Algebraic.ops_laws (hq : q.Algebraic) : (q.ops hq).Laws where
  idem p x t := hq (.idem p x t)
  lower p p' _ _ h _ _ k := hq (.lower p p' h k)
  comm p x y s t := hq (.comm p x y s t)
  gate_one := hq .gate_one
  gate_mul e e' := hq (.gate_mul e e')
  gate_proj p x t e := hq (.gate_proj p x t e)

theorem action_ops (hq : q.Algebraic) : (q.ops hq).action = q :=
  funext fun g => by cases g <;> rfl

/-- A panel from an algebraic action with the given prices. -/
@[instance_reducible]
def panel [Abel C] [Measured C] [Abel D] [Measured D]
    (q : Action Ω F) (hF : F.Scales 1) (hq : q.Algebraic) (hp : q.Prices L) :
    Panel Ω C D where
  toPanelOps := q.ops hq
  rate := L.rate
  rate_nonneg := L.rate_nonneg
  laws := hq.ops_laws
  exactJ := hF.exact
  len_J := hF.len_eq
  rank_proj p x t := hp (.single p x t)
  rank_pair p x y :=
    ⟨L.pair p x y, L.prob p x y, L.mom p x y, fun s t => hp (.pair p x y s t)⟩

variable {C' D' E : Ac} {F' : AF C' D'}

/-- To intertwine words it suffices to intertwine generators. -/
theorem square (q : Action Ω F) (p : Action Ω F')
    (G : AF D E) (H : AF D' E) {X Y}
    (f : Mor (G (F X)) (H (F' Y)))
    (hf : ∀ g, G.map ((q g).app X) ≫ₐ f = f ≫ₐ H.map ((p g).app Y))
    (w : Word Ω) :
    G.map ((q.eval w).app X) ≫ₐ f = f ≫ₐ H.map ((p.eval w).app Y) := by
  induction w with
  | atom g => exact hf g
  | id => simp
  | seq _ _ hi hj =>
    simp only [eval, AT.seq_app, AF.map_seq]
    rw [Mor.seq_assoc, hj, ← Mor.seq_assoc, hi, Mor.seq_assoc]
  | compl _ hi => simp [Mor.seq_sub, Mor.sub_seq, hi]

end Action

end OAI.NumberTheory.Langlands.Panel
