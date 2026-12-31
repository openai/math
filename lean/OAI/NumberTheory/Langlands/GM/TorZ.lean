module

public import OAI.NumberTheory.Langlands.GMMatrix
public import OAI.NumberTheory.Langlands.GM.Torus

/-!
# Torus Zariski closed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

open LAG Set

lemma reg_entry (i j : ι) : Regular ℂ (fun g : Aˣ => g.val i j) :=
  (regular_gl_iff.mp regular_id).1 i j

lemma reg_inv_entry (i j : ι) : Regular ℂ (fun g : Aˣ => g⁻¹.val i j) :=
  (regular_gl_iff.mp regular_id).2 i j

lemma reg_tor (w : Weight G) :
    ∃ f : Aˣ → ℂ, Regular ℂ f ∧ ∀ t : Tor G, f (torPoint t) = t w := by
  obtain ⟨m, rfl⟩ := wtInt_surjective G w
  rw [wtInt_sum]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, regular_const (y := 1), by simp⟩
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    have aux (k : ℤ) : ∃ f : Aˣ → ℂ, Regular ℂ f ∧
        ∀ t : Tor G, f (torPoint t) = t (k • eps G i) := by
      cases k with
      | ofNat n =>
        exact ⟨_, (reg_entry i i).pow n, fun t => by rw [AddChar.map_zsmul_eq_zpow]; simp [val_torPoint]⟩
      | negSucc n =>
        refine ⟨_, (reg_inv_entry i i).pow (n+1), fun t => ?_⟩
        rw [← map_inv, val_torPoint, AddChar.map_zsmul_eq_zpow]
        simp [AddChar.map_neg_eq_inv]
    obtain ⟨f,hf,ef⟩ := aux (m i)
    obtain ⟨g,hg,eg⟩ := ih
    exact ⟨_, hf.mul hg, fun t => by rw [ef,eg,t.map_add_eq_mul]⟩

lemma tor_zclosure (G : Subgroup Aˣ) :
    zClosure ℂ (range (torPoint (G := G))) ⊆ range (torPoint (G := G)) := by
  choose f hf ef using reg_tor (G := G)
  rintro a ha
  let t : Tor G := {
    toFun := fun w => f w a
    map_zero_eq_one' := (hf 0).eqOn_zClosure (regular_const (y := 1))
      (by rintro _ ⟨u,rfl⟩; simp [ef]) ha
    map_add_eq_mul' := fun x y => (hf (x+y)).eqOn_zClosure ((hf x).mul (hf y))
      (by rintro _ ⟨u,rfl⟩; dsimp only; rw [ef,ef,ef,u.map_add_eq_mul]) ha }
  refine ⟨t, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [val_torPoint]
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    exact (hf _).eqOn_zClosure (reg_entry i i)
      (by rintro _ ⟨u,rfl⟩; dsimp only; rw [ef,val_torPoint,diagonal_apply_eq]) ha
  rw [diagonal_apply_ne _ h]
  exact regular_const.eqOn_zClosure (reg_entry i j)
    (by rintro _ ⟨u,rfl⟩; dsimp only; rw [val_torPoint,diagonal_apply_ne _ h]) ha
