module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Match
public import OAI.NumberTheory.Langlands.AG.Calibration

/-!
# Vouchers

Evidence for reading an EO class by a given script: priced exponential
matching of a weak K class whose charge gives the EO class (in the
specified degree).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open _root_.CategoryTheory AG Space Counter Lab Filter

namespace Node

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

abbrev E (X : Node k) := EO X.gd X.cap

namespace Tower

variable [ChowCharge k] {A : Type} [Preorder A] (T : Tower k A)

def Warm : Prop :=
  ∀ a : A, ∀ᶠ b in atTop, ∃ h : a ≤ b, EO.Calibrates (T.step h).map (T.strict h)

end Tower
end Node

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

def Priced (P : Counter S σ) (s : P.desk.Script) (j : ℕ) :=
  ∃ t : RateTag, t.j = j ∧ ∃ r y, (orthant σ).NN y ∧
    P.dir.Cheap s t r (P.dir.old.vec y)

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

namespace Window
variable {P : Counter S σ} {X : Node R.k}

structure Voucher (w : Window X P) (s : P.desk.Script) (j : ℕ) (α : X.E) : Prop where
  priced : Priced P s j
  witness : ∃ x, w.Matches s j x ∧ EO.part j (EO.charge x) = EO.part j α


variable {w : Window X P} {s : P.desk.Script} {j : ℕ} {α : X.E}

lemma Voucher.eligible (h : w.Voucher s j α) : P.dir.Eligible s :=
  let ⟨t,_,p⟩ := h.priced
  ⟨t,p⟩

lemma Voucher.reach (h : w.Voucher s j α) (p : P.Healthy)
    {y} (hy : (orthant σ).Pos y) :
    ∃ t : RateTag, t.j = j ∧ ∃ r, P.dir.Cheap s t r (P.dir.old.vec y) := by
  obtain ⟨t,e,_,z,_,c⟩ := h.priced
  obtain ⟨_,a,l⟩ := hy.exists_fits z
  exact ⟨t,e,_,c.shrink a (by rw [← map_smul]; exact p.valid.safe.le l.le)⟩

end Window

namespace City

variable {A : Type} [Preorder A] {T : Node.Tower R.k A}
  (C : City S σ T)

abbrev Voucher {a} (i : C.cells a) (s : C.Script i) (j : ℕ) (α : (T.obj a).E) :=
  (C.win i).Voucher s j α

/-- At least one voucher of a coherent family is available, at
arbitrarily high age. -/
def Issuing : Prop :=
  ∀ (j : ℕ) (α : ∀ a, (T.obj a).E),
    (∀ ⦃a b⦄ (h : a ≤ b), EO.pull (T.step h).map (T.strict h) (α a) = α b) →
    ∀ a, ∃ b ≥ a, ∃ (i : C.cells b) (s : C.Script i), C.Voucher i s j (α b)

end City
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
