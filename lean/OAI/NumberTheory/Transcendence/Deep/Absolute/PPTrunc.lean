module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PP
public import OAI.NumberTheory.Transcendence.Deep.Absolute.BTensor
public import OAI.NumberTheory.Transcendence.Deep.Absolute.TensorUp
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PDAlg

/-! Truncated comparison and integral period coefficients. -/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.PP

open Arith.Local AlgebraicGeometry

/-- Rational period coefficients over O_Cp. -/
abbrev TC (p : ℕ) [Fact p.Prime] (L : ℕ∞) :=
  BT p (integers ℂ_[p]) L

/-- Integral period coefficients over O_Qpbar. -/
abbrev PC (p : ℕ) [Fact p.Prime] (L : ℕ∞) (N : ℕ∞ := ⊤) :=
  PD p (integers (Qpbar p)) L N

variable (pp : PP) {p : ℕ} [Fact p.Prime]
  {X Y : Cell (SchFT (Qpbar p))} {i : ℤ}

/-- Truncated comparison. -/
def trunc (L : ℕ) (x : X.HD i) : TC p L ⊗[ℚ_[p]] X.ET p i :=
  tensorCoeff (BPos.proj L) (pp p X i x)

/-- From integral to rational period coefficients. -/
def inc (p : ℕ) [Fact p.Prime] (L : ℕ∞) :
    PC p L →ₐ[ℤ_[p]] TC p L :=
  BT.inc.comp (PD.mapAlg p L ⊤ (algebraMap _ _))


lemma inc_apply {L : ℕ∞} (x : PC p L) :
    inc p L x = BT.inc (PD.map p L ⊤ (algebraMap _ _) x) := rfl

lemma inc_t (e : Cyclo p (integers (Qpbar p))) (L : ℕ∞) :
    inc p L (PD.t L ⊤ e) = BT.t (e.map (algebraMap _ _)) L := by
  rw [inc_apply, PD.map_t, BT.inc_t]

lemma inc_lower {L L' : ℕ∞} (hl : L' ≤ L) (x : PC p L) :
    inc p L' (PD.lowerAlg hl (le_refl _) x) =
      BT.lower hl (inc p L x) := by
  rw [inc_apply, PD.lowerAlg_apply, ← PD.lower_map, ← BT.lower_inc, inc_apply]

def onInt (g : GQp p) : integers (Qpbar p) →+* integers (Qpbar p) :=
  MulSemiringAction.toRingHom _ _ g

lemma onInt_coe (g : GQp p) (x : integers (Qpbar p)) :
    (onInt g x : Qpbar p) = g x := rfl

lemma onInt_commutes (g : GQp p) :
    (algebraMap _ _).comp (onInt g) =
      (galInt g).comp (algebraMap _ _) := by
  ext x
  simp [galInt_coe, onInt_coe]

lemma inc_map {L : ℕ∞} (g : GQp p) (x : PC p L) :
    inc p L (PD.mapAlg p L ⊤ (onInt g) x) =
      BT.map p L (galInt g) (inc p L x) := by
  rw [inc_apply, PD.mapAlg_apply, ← PD.map_comp, onInt_commutes, PD.map_comp, inc_apply, BT.map_inc]


/-- The forward arrow on period cohomology, from integral to truncated. -/
def pay (L : ℕ∞) :
    PC p L ⊗[ℤ_[p]] X.ETZ p i →ₗ[ℤ_[p]] TC p L ⊗[ℚ_[p]] X.ET p i :=
  tensorUp ℚ_[p] (inc p L)

lemma pay_tmul {L : ℕ∞} (c : PC p L) (x : X.ETZ p i) :
    pay L (c ⊗ₜ[ℤ_[p]] x) = inc p L c ⊗ₜ[ℚ_[p]] (1 ⊗ₜ[ℤ_[p]] x) :=
  tensorUp_tmul ..

lemma pay_lower {L L' : ℕ∞} (hl : L' ≤ L)
    (x : PC p L ⊗[ℤ_[p]] X.ETZ p i) :
    pay L' (tensorCoeff (PD.lowerAlg hl (le_refl _)) x) =
      tensorCoeff (BT.lower hl) (pay L x) :=
  tensorUp_tensorCoeff _ _ _ _ _ (inc_lower hl) _

lemma pay_pull {L : ℕ∞} (f : X ⟶ Y)
    (x : PC p L ⊗[ℤ_[p]] Y.ETZ p i) :
    pay L ((Cell.pullETZX (SFT.forget _) p i f).baseChange _ x) =
      (Cell.pullETX (SFT.forget _) p i f).baseChange _ (pay L x) :=
  tensorUp_baseChange ..

lemma pay_shift {L : ℕ∞} {s j : ℤ} (h : s+j=i)
    (x : PC p L ⊗[ℤ_[p]] (X.shift s).ETZ p i) :
    pay L ((X.shiftETZX (SFT.forget _) p h).toLinearMap.baseChange _ x) =
      (X.shiftETX (SFT.forget _) p h).toLinearMap.baseChange _ (pay L x) :=
  tensorUp_baseChange ..

lemma pay_along {L : ℕ∞} (g : GQp p) (f : Cell.Along X Y (Sp.map g.toRingHom))
    (x : PC p L ⊗[ℤ_[p]] Y.ETZ p i) :
    pay L (tensorCoeff (PD.mapAlg p L ⊤ (onInt g)) ((f.pullETZ p i).baseChange _ x)) =
      tensorCoeff (BT.map p L (galInt g)) ((f.pullET p i).baseChange _ (pay L x)) := by
  rw [pay, tensorUp_tensorCoeff _ _ _ _ _ (inc_map g), tensorUp_baseChange]
  rfl

lemma tensorCoeff_proj_act (g : GQp p) (L : ℕ)
    (x : BDPlus p ⊗[ℚ_[p]] X.ET p i) :
    tensorCoeff (BPos.proj L) (tensorCoeff (BDPlus.act g).toAlgHom x) =
      tensorCoeff (BT.map p L (galInt g)) (tensorCoeff (BPos.proj L) x) := by
  rw [← tensorCoeff_comp, ← tensorCoeff_comp]
  congr 2
  exact AlgHom.ext fun _ => by
    simp [BDPlus.act_def, BPos.map_proj]

lemma trunc_lower {L L' : ℕ} (hl : (L' : ℕ∞) ≤ L) (x : X.HD i) :
    tensorCoeff (BT.lower hl) (pp.trunc L x) = pp.trunc L' x := by
  rw [trunc, ← tensorCoeff_comp]
  have e : (BT.lower hl).comp (BPos.proj L) =
      BPos.proj (p := p) (R := integers ℂ_[p]) L' :=
    AlgHom.ext (BPos.lower_proj hl)
  rw [e, trunc]

variable [pp.Core]

lemma trunc_pull (L : ℕ) (f : X ⟶ Y) (x : Y.HD i) :
    pp.trunc L (Cell.pullD i f x) =
      (Cell.pullETX (SFT.forget _) p i f).baseChange _ (pp.trunc L x) := by
  rw [trunc, pp.pull, tensorCoeff_baseChange, trunc]

lemma trunc_along (L : ℕ) (g : GQp p) (f : Cell.Along X Y (Sp.map g.toRingHom)) (x : Y.HD i) :
    pp.trunc L (f.pullD i x) =
      tensorCoeff (BT.map p L (galInt g)) ((f.pullET p i).baseChange _ (pp.trunc L x)) := by
  rw [trunc, pp.along, tensorCoeff_proj_act, tensorCoeff_baseChange, trunc]

end OAI.NumberTheory.Transcendence.Deep.PP
