module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rotor

/-!
# Conventions at a turn

When rotating the last leg to the beginning, replace
its tag polynomial by the p-th power. Similarly scale
the precision by p (if not exact).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

variable {R : Roster} {S : Shape R} (r : S.Rotor)

def lap : S.Panel → ℤ
  | ⟨i, .inl j⟩ => (r.wheel i).k j
  | ⟨_, .inr _⟩ => 0

/-- Last-to-first. Only asks about one slot. -/
def Last (i : R.I) : Prop :=
  0 < (S.profile i).word.length ∧ ∀ j,
  (((r.wheel i).e j).val = j.val + 1 ∧ (r.wheel i).k j = 0) ∨
  (((r.wheel i).e j).val = 0 ∧ j.val + 1 = (S.profile i).word.length ∧ (r.wheel i).k j = 1)

def scale (j : S.Panel) : ℕ+ :=
  ⟨R.p, (Fact.out : R.p.Prime).pos⟩ ^ (r.lap j).toNat

/-- Width on each panel scales inversely with its depth. -/
def width : (S.Panel → ℝ) →ₗ[ℝ] (r.dst.Panel → ℝ) where
  toFun w k := w (r.panel.symm k) / (R.p : ℝ)^r.lap (r.panel.symm k)
  map_add' _ _ := by ext; simp [add_div]
  map_smul' _ _ := by ext; simp [mul_div_assoc]


@[simp] lemma width_panel (w j) :
    r.width w (r.panel j) = w j / (R.p : ℝ)^r.lap j := by
  simp [width]


/-- Turn data forward (meaningful with nonnegative lap). -/
def turn (A : Ordnance S) : Ordnance r.dst :=
  { A with
    T :=
      { q := fun k => A.T.q (r.panel.symm k) ^ (r.scale (r.panel.symm k) : ℕ)
        vanishes := fun _ => by rw [Polynomial.eval_pow, A.T.vanishes, zero_pow (by positivity)] }
    N := fun k => (A.N (r.panel.symm k)).map ((r.scale (r.panel.symm k)) * ·) }


@[simp] lemma turn_q (A j) :
    (r.turn A).T.q (r.panel j) = A.T.q j ^ (r.scale j : ℕ) := by simp [turn]

@[simp] lemma turn_n (A j) :
    (r.turn A).N (r.panel j) = (A.N j).map ((r.scale j) * ·) := by simp [turn]


end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
