module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Compat
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc

/-!
# Integral periods for integral model classes

This file prepares a strengthening on the integral image, `PP.Honest`.
For a good model over a ring factoring to the unramified integers,
integral de Rham classes should compare to étale classes with A_cris
coefficients.

We say that an A_cris period redeems a class when it realizes its
comparison (as a B_dR^+ period). We obtain a Frobenius match in the
sense used in `Compat` when phi applied to the redeeming coefficient
redeems a second class.

Also criteria via truncated periods and entrywise consequences
(`Redeemed.repr`, `repr_full`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PP

open CategoryTheory AlgebraicGeometry Arith.Local
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {X Y : Cell (SchFT (Qpbar p))} {i : ℤ}

/-- Integral period space over O_Qpbar. -/
abbrev Coupons (X : Cell (SchFT (Qpbar p))) (i : ℤ) :=
  PC p ⊤ ⊗[ℤ_[p]] X.ETZ p i

variable (pp : PP)

def Redeems (c : Coupons X i) (x : X.HD i) : Prop :=
  tensorCoeff BT.pos (pay ⊤ c) = pp p X i x

def Redeemed (x : X.HD i) : Prop :=
  ∃ c, pp.Redeems c x

variable {pp}

lemma redeems_iff {c : Coupons X i} {x : X.HD i} :
    pp.Redeems c x ↔
      ∀ n : ℕ, pay n (tensorCoeff (PD.lowerAlg le_top (le_refl _)) c) = pp.trunc n x := by
  have e (n : ℕ) :
      (BPos.proj (p := p) (R := integers ℂ_[p]) n).comp BT.pos =
        BT.lower le_top :=
    AlgHom.ext (BT.proj_pos n)
  simp only [Redeems, pay_lower, ← e, tensorCoeff_comp, trunc]
  exact ⟨fun h n => congrArg _ h, tensorProj_ext⟩

namespace Redeems
variable {c : Coupons X i} {x : X.HD i}

lemma full (h : pp.Redeems c x) :
    tensorCoeff (BT.toBD p) (pay ⊤ c) = pp.full p X i x := by
  have e : ((BD.inc p).restrictScalars ℚ_[p]).comp BT.pos = BT.toBD p :=
    AlgHom.ext fun z => (BT.toBD_def z).symm
  rw [← e, tensorCoeff_comp, h]
  rfl

lemma coeff (h : pp.Redeems c x) :
    tensorCoeff (BC p).val (tensorCoeff BC.inc (pay ⊤ c)) = pp.full p X i x := by
  have e : (BC p).val.comp BC.inc = BT.toBD p := AlgHom.ext BC.coe_inc
  rw [← tensorCoeff_comp, e, h.full]

lemma pull [pp.Core] (h : pp.Redeems c x) (f : Y ⟶ X) :
    pp.Redeems ((Cell.pullETZX (SFT.forget _) p i f).baseChange _ c)
      (Cell.pullD i f x) := by
  rw [Redeems, pay_pull, tensorCoeff_baseChange, h, pp.pull]

lemma match_phi (φ : PC p ⊤ →ₐ[ℤ_[p]] PC p ⊤) (he : ∀ a, φ a = PD.φ a)
    (h : pp.Redeems c x) {y : X.HD i} (k : pp.Redeems (tensorCoeff φ c) y) :
    pp.Match x y := by
  refine ⟨_, h.coeff, ?_⟩
  have e : (BC.φ (p := p)).comp BC.inc = BC.inc.comp BT.φ := AlgHom.ext BC.φ_inc
  have t : pay ⊤ (tensorCoeff φ c) = tensorCoeff BT.φ (pay ⊤ c) :=
    tensorUp_tensorCoeff _ _ _ _ _ (fun a => by rw [he, inc_apply, inc_apply, BT.φ_inc, PD.φ_map]) _
  rw [← tensorCoeff_comp BC.inc, e, tensorCoeff_comp, ← t, k.coeff]

end Redeems

lemma Redeemed.pull [pp.Core] {x : X.HD i} (h : pp.Redeemed x) (f : Y ⟶ X) :
    pp.Redeemed (Cell.pullD i f x) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.pull f⟩

section Entry

variable {κ : Type*} (b : Module.Basis κ ℚ_[p] (X.ET p i)) (j : κ)

/-- Integrality in one coordinate. -/
def EntryIntegral : Prop :=
  ∀ z : X.ETZ p i, ∃ a : ℤ_[p], b.repr (1 ⊗ₜ[ℤ_[p]] z) j = (a : ℚ_[p])

variable {b j}

lemma EntryIntegral.repr_pay (h : EntryIntegral b j) (L : ℕ∞)
    (x : PC p L ⊗[ℤ_[p]] X.ETZ p i) :
    ∃ a : PC p L, (b.baseChange _).repr (pay L x) j = inc p L a := by
  induction x with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨a', ha'⟩ := hy
    exact ⟨a + a', by rw [map_add, map_add, Finsupp.add_apply, ha, ha', map_add]⟩
  | tmul a z =>
    obtain ⟨r, hr⟩ := h z
    refine ⟨r • a, ?_⟩
    rw [pay_tmul, Module.Basis.baseChange_repr_tmul, hr, map_smul]
    exact IsScalarTower.algebraMap_smul ℚ_[p] r _

lemma Redeemed.repr {x : X.HD i} (h : pp.Redeemed x) (hb : EntryIntegral b j) :
    ∃ a : AC p (integers ℂ_[p]), (b.baseChange _).repr (pp p X i x) j =
      BT.pos (BT.inc a) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨a, ha⟩ := hb.repr_pay _ c
  rw [← h, repr_tensorCoeff, ha, inc_apply]
  exact ⟨_, rfl⟩

lemma Redeemed.repr_full {x : X.HD i} (h : pp.Redeemed x) (hb : EntryIntegral b j) :
    ∃ a : AC p (integers ℂ_[p]), (b.baseChange _).repr (pp.full p X i x) j =
      BT.toBD p (BT.inc a) := by
  obtain ⟨a, ha⟩ := h.repr hb
  exact ⟨a, by rw [full, repr_tensorCoeff, ha, BT.toBD_def]; rfl⟩

end Entry

open Crys Cell

/-- Integrality for classes coming from good models. -/
def Honest (pp : PP) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {σ : R →+* Qpbar p}
    (u : R →+* integers (unram p)), σ = (algebraMap _ (Qpbar p)).comp u →
    ∀ {J : Type} [SmallCategory J] {D : J ⥤ SchFT R}, Good D →
      ∀ {A : Cell J} {i : ℤ} {X : Cell (SchFT (Qpbar p))}
        (f : Along X (A.map D) (Sp.map σ)) (x : (A.map D).HN i),
        pp.Redeemed (X.fromN i (f.pullN i x))

lemma redeemed_of_cart [pp.Core] {R : Type} [CommRing R] {σ : R →+* Qpbar p}
    {J : Type} [SmallCategory J] {D : J ⥤ SchFT R} {A : Cell J}
    {E : J ⥤ SchFT (Qpbar p)} (c : SFT.CartNat (Sp.map σ) E D)
    {x : (A.map D).HN i}
    (h : pp.Redeemed ((A.map E).fromN i ((A.cartAlong c).pullN i x)))
    (f : Along X (A.map D) (Sp.map σ)) :
    pp.Redeemed (X.fromN i (f.pullN i x)) := by
  rw [← (A.isCart_cartAlong c).lcomp_vertLift f, Along.pullN_apply, Along.pull_lcomp,
    Cx.Hom.comp_H]
  simpa only [pullD_fromN, Along.pullN_apply, AddMonoidHom.comp_apply] using
    h.pull ((A.isCart_cartAlong c).vertLift f)

end OAI.NumberTheory.Transcendence.Deep.PP
