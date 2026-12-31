module

public import OAI.NumberTheory.Langlands.LatticeModifications.Census
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Prismatic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease

/-! Ingredients of the orchard of a Crown. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type}

namespace Rise

/-- Choice of presentation for the pigments in a crown's orchard.
Recall `g.Pigments` is `I → S.clock.Pigment → ℝ`. -/
abbrev Wheel (g : Rise l I) (σ : Type) := (σ → ℝ) ≃ₗ[ℝ] g.Pigments

/-- Canonical full (curried) presentation. -/
def full (g : Rise l I) : g.Wheel (I × S.clock.Pigment) where
  toFun x i j := x (i,j)
  invFun w j := w j.1 j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unary vocabulary. -/
def one (g : Rise l Unit) : g.Wheel S.clock.Pigment where
  toFun x _ := x
  invFun w := w ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Rise

open AG

variable [Fintype I] [DecidableEq I]

namespace Crown

variable {g : Rise l I} {D : Diadem g} (k : Crown D)

abbrev B := D.A.bunker.trim k.on

abbrev row (X : D.Rig) (h : k.on X) : k.B.I := ⟨X,h⟩

theorem policy : k.B.Policy :=
  k.epoch.armed.policy.trim (fun _ _ le h => k.up h (Ordnance.bunker_below.mp le)) k.nonempty

abbrev ledger : k.B.Ledger := k.epoch.ledger.trim k.on

theorem paid : k.ledger.Paid := k.epoch.paid.trim _

theorem crop_nonempty (X : D.Rig) : Nonempty (k.crop X).ι := by
  have : 0 < (k.crop X).gross (X.farm.hrz 1) := by
    rw [k.gross_hrz]
    exact Shape.volume_pos _ (fun _ => zero_lt_one)
  by_contra hn
  let hempty := not_nonempty_iff.mp hn
  simp [Farm.Crop.gross] at this

theorem site_nonempty : Nonempty k.B.Site := by
  obtain ⟨X,h⟩ := k.nonempty
  obtain ⟨i⟩ := k.crop_nonempty X
  obtain ⟨x,_⟩ := k.policy.realize (k.row X h) ((k.crop X).row i)
  exact ⟨x⟩

def anchor := k.site_nonempty.some

abbrev fee (X : D.Rig) (h : k.on X) : VDivR X.farm.param →ₗ[ℝ] k.B.Site → ℝ :=
  k.B.fee (k.row X h)

theorem fee_mem (X h d) : k.fee X h d ∈ k.B.costs := k.B.fee_mem _ _

theorem costs {v} (h : v ∈ k.B.costs) : ∃ X h d, k.fee X h d = v := by
  obtain ⟨⟨X, hx⟩, d, hd⟩ := k.policy.toFiltered.mem_costs.mp h
  exact ⟨X,hx,d,hd⟩

theorem fee_nonneg (X h d) : 0 ≤ k.fee X h d ↔ VDivR.Effective d :=
  k.policy.fee_nonneg (i := k.row X h) _

theorem fee_move {X Y : D.Rig} (a : X.Arrow Y) (hX hY d) :
    k.fee Y hY (a.transplant.fee d) = k.fee X hX d :=
  Bunker.fee_move (B := k.B) (i := k.row X hX) (j := k.row Y hY) a.move d

theorem dim : k.B.dim = S.clock.totalDim * Fintype.card I := g.dim _

variable {σ : Type} (w : g.Wheel σ)

def estate : k.B.Estate σ where
  wide x := g.Bright (g.split (w x))
  credit := False
  L i := (k.price i.1 i.2).comp (g.split.comp w.toLinearMap)

abbrev O : Pillar.Orchard σ := (k.estate w).orchard k.ledger

theorem estate_L (X h x) :
    (k.estate w).L (k.row X h) x = k.price X h (g.split (w x)) := rfl

theorem wide (x) : (k.O w).wide x ↔ g.Bright (g.split (w x)) := .rfl

theorem hot (x a) : (k.O w).hot x a ↔
    ∃ X h d, k.fee X h d = a ∧
      k.price X h (g.split (w x)) - X.farm.cl d ∈ X.farm.special.gd.positive :=
  Subtype.exists

theorem weak (x a) : (k.O w).weak x a ↔
    ∃ X h d, k.fee X h d = a ∧
      k.price X h (g.split (w x)) - X.farm.cl d ∈ X.farm.special.gd.weak :=
  Subtype.exists

end Crown

end OAI.NumberTheory.Langlands.LatticeModifications
