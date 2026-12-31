module

public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Two-lane sorting of cuts

We use low/high, a dimension-conserving ensemble of operations, to manage
the hidden-rank PPE estimate of BSDRank §9.3. These are also convenient
for naturality: they preserve any common base cut on the unused factors,
so there is no special preimage truncation rule.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open CategoryTheory.Langlands

open scoped Ac

variable {N : Ac.{0}} [Abel N] {X Y X' Y' : N}

def low (f : Mor X Y) (U : Sb X) (V : Sb Y) :=
  U ⊓ f.pull V

def high (f : Mor X Y) (U : Sb X) (V : Sb Y) :=
  f.push U ⊔ V

theorem low_mono (f : Mor X Y) {U U' : Sb X} {V V' : Sb Y}
    (hu : U ≤ U') (hv : V ≤ V') : low f U V ≤ low f U' V' :=
  inf_le_inf hu (f.pull_mono hv)

theorem high_mono (f : Mor X Y) {U U' : Sb X} {V V' : Sb Y}
    (hu : U ≤ U') (hv : V ≤ V') : high f U V ≤ high f U' V' :=
  sup_le_sup (f.push_mono hu) hv

theorem push_low {f : Mor X Y} (i : Mor X X') (j : Mor Y Y')
    (hj : j.Monic) (g : Mor X' Y') (comm : f ≫ₐ j = i ≫ₐ g) (U V) :
    i.push (low f U V) = low g (i.push U) (j.push V) := by
  unfold low
  rw [← Mor.push_inf_pull, ← Mor.seq_pull, ← comm, Mor.seq_pull, hj.pull_push]

theorem push_high {f : Mor X Y} (i : Mor X X') (j : Mor Y Y') (g : Mor X' Y')
    (comm : f ≫ₐ j = i ≫ₐ g) (U V) :
    j.push (high f U V) = high g (i.push U) (j.push V) := by
  unfold high
  rw [Mor.push_sup, ← Mor.seq_push, comm, Mor.seq_push]

variable [Tensor N] [TensorExact N] {Z : N}

theorem low_tensor (f : Mor X Y) (U V) (W : Sb Z) :
    (low f U V).tensor W = low (f ▷ₐ Z) (U.tensor W) (V.tensor W) := by
  rw [Sb.tensor_eq_push_right, Sb.tensor_eq_push_right, Sb.tensor_eq_push_right,
    ← push_low (f := f ▷ₐ W.obj) (X ◁ₐ W.incl) (Y ◁ₐ W.incl)
      ((tLeft_exact Y).map_monic W.incl_monic) (f ▷ₐ Z) (by strings)]
  unfold low
  rw [(tRight_exact _).sub_inf, (tRight_exact _).sub_pull]
  rfl

theorem high_tensor (f : Mor X Y) (U V) (W : Sb Z) :
    (high f U V).tensor W = high (f ▷ₐ Z) (U.tensor W) (V.tensor W) := by
  unfold high
  simp only [Sb.sup_tensor]
  exact congrArg (· ⊔ _) (by simpa using (Sb.push_tensor f (aid Z) U W).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

