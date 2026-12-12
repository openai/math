module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffSetup
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.LineAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GridEff
import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSuitable

/-!
# Computing fronts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open AlgebraicGeometry CategoryTheory Matrix
open Effective Deep Groups Measurement Cell Trellis
local notation "cc" => algebraMap ℚ ℂ

open Curves
open scoped GeoSpace StageEff

/-! ## Choosing the base -/

section

open Polynomial

private def base_ok (X : Line ℚ) (a : ℚ) : Prop :=
  X.d.Separable ∧
  (∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ X.d = Polynomial.X * Q.map (algebraMap ℤ ℚ)) ∧
  2 ≤ (X.poles cc).card ∧ 0 < a ∧ 10 * a ≤ 1 ∧
  ∀ z ∈ X.poles cc, z ≠ 0 → 10 * (a : ℝ) < ‖z‖

private lemma semi_base_ok [ESABase] :
    Can (INPUT X a, semi (base_ok X a)) := by
  eff_intro X a
  eff_have := sa_card_finset ℂ (X.poles cc)
  · eff
  · eff
  · esa_eff
  unfold base_ok Polynomial.Separable IsCoprime
  esa_eff [esa.decide]

@[effect] lemma enum_base [ESABase] [LineAPI] : Can (enumerate L.Base) := by
  eff_enum fun p : Σ X : Line ℚ, {a // base_ok X a} =>
    (⟨p.1,p.2.property.1,p.2.property.2.1,p.2.property.2.2.1,p.2.val,p.2.property.2.2.2.1,
      p.2.property.2.2.2.2.1,p.2.property.2.2.2.2.2⟩ : L.Base)
  · exact fun B => ⟨⟨B.line,B.a,B.sep,B.shape,B.card,B.pos,B.small,B.clear⟩,rfl⟩
  · eff [semi_base_ok]
  · eff_intro p
    eff_change getE p.1 ∧ₑ getE p.2.val
    eff

end

@[effect] lemma can_power [ESABase] :
    Can (INPUT B C e, getE (Power B C e)) := by
  eff_intro B C e
  eff_via 0 < e ∧ (∀ z ∈ B.plane, z^e ∈ C.plane) ∧ (2 * B.a)^e ≤ C.a
  · esa_eff [esa.decide]
  · exact propext ⟨fun ⟨p,o,s⟩ => ⟨p,fun z => o _ z.2,s⟩,
      fun ⟨p,o,s⟩ => ⟨p,fun z hz => o ⟨z,hz⟩,s⟩⟩

@[effect] lemma can_power_loop [ESABase] :
    Can (INPUT B C e, ALL h : Power B C e,
      INPUT γ, getE (h.loop γ)) := by
  eff_intro B C e h γ
  eff_have : esa h.map
  · unfold Power.map
    esa_eff
  eff_have : getE h.head
  · rw [h.head_eq]
    unfold segPath
    esa_eff
  unfold Power.loop Power.path
  esa_eff

@[effect] lemma can_stretch : Can (ESETUP S, getE (stretch S)) := by
  unfold stretch
  eff

/-! ## Saturation -/

@[effect] lemma can_subbasis_data :
    Can (SINDEX m n, INPUT Z : Subbasis m n,
      getE Z.basis ∧ₑ getE Z.push ∧ₑ getE Z.left) := by
  eff_intro' m n (Z,h)
  eff_apply h

@[effect] lemma enum_subbasis : Can (SINDEX m n, enumerate (Subbasis m n)) := by
  eff_intro' m n
  eff_enum fun p : GL m ℚ × Matrix n m ℤ × Matrix m n ℤ =>
    Subbasis.mk p.1 p.2.1 p.2.2
  · exact fun Z => ⟨(Z.basis,Z.push,Z.left),rfl⟩
  · eff
  · eff_intro (p,h)
    eff_apply h

@[effect] lemma can_fits :
    Can (SINDEX m n, INPUT Z : Subbasis m n, INPUT b G,
      getE (Z.Fits b G)) := by
  unfold Subbasis.Fits
  eff

/-! ## Front operations -/

@[effect] lemma can_front_data :
    Can (SINDEX n F I, ALL B : L.Base, INPUT M : Front B n F I,
      getE M.mon ∧ₑ getE M.basis ∧ₑ getE M.read ∧ₑ getE M.write ∧ₑ getE M.twist) := by
  eff_intro' n F I B (M,h)
  eff_apply h

@[effect] lemma can_front_mk :
    Can (SINDEX n F I, ALL B : L.Base, INPUT b m r w t,
      getE (Front.mk b m r w t : Front B n F I)) := by
  eff_intro' n F I B b m r w t
  eff_change getE m ∧ₑ getE b ∧ₑ getE r ∧ₑ getE w ∧ₑ getE t
  eff

@[effect] lemma can_limit :
    Can (SINDEX m n F I, ALL B : L.Base,
      INPUT (M : Front B n F I) (Z : Subbasis m n),
      getE (M.limitQuotient Z)) := by
  unfold Front.limitQuotient
  eff

@[effect] lemma can_piece [ESABase] [StageEff] :
    Can (ESETUP S, INPUT B, ALL h : Power B S.base (stretch S),
      getE (piece S h)) := by
  unfold piece Probe.ηQ
  eff

@[effect] lemma can_gather :
    Can (SINDEX I,
      ALL (f t : I → Type) [∀ i, DecidableEq (f i)] [∀ i, DecidableEq (t i)]
        [∀ i, Fintype (f i)] [∀ i, Fintype (t i)]
        [∀ i, ERep (f i)] [∀ i, ERep (t i)] (B : L.Base),
      (INPUT i, finData (f i)) ⟶ₑ (INPUT i, finData (t i)) ⟶ₑ
      INPUT M : ∀ i, Front B (t i) (f i) Unit,
      getE (Front.gather M)) := by
  unfold Front.gather bothMatrix inBoth outBoth blockOut blockIn MatrixApprox.basisMap
  eff

/-! ## Computing actual fronts and restriction -/

variable {pp : PP} [EtaleAnFacts] (hc : Complete pp)
include hc

lemma saturate : Can (SINDEX m n,
    INPUT b : Matrix n m ℚ, ALL _ : Function.Injective (b.map cc).mulVec,
    INPUT G : GL n ℚ, FIND Z, Subbasis.Fits Z b G) := by
  eff_intro' m n b h G
  eff_search
  · exact hc.saturation b h G
  · eff
  · eff

lemma restriction : Can (INPUT (B : L.Base) (n m F I : EFI)
    (M : Front B n F I) (b : Matrix n m ℚ),
    ALL _ : Function.Injective (b.map cc).mulVec,
    SOME Z, ensureE (Subbasis.Fits Z b M.basis)
      (getE Z ∧ₑ getE (M.limitQuotient Z))) := by
  eff_intro B n m F I M b h
  eff_obtain Z z := (saturate hc) m n b h M.basis
  · eff
  · eff
  · eff
  · eff
  eff_use Z
  eff_split
  · eff
  · exact z

variable [ESABase] [StageEff] [LineAPI]

lemma find_base : Can (INPUT (k : ℕ) (d : Fin k → DStrong),
    FIND B : L.Base, Suitable B (fun i => (d i).val.obj)) := by
  eff_intro k d
  eff_search
  · exact hc.suitable _
  · eff
  · unfold Suitable; eff

lemma actual_witness :
    Can (SINDEX n, INPUT w : Witness pp n,
      ALL (x : GeoSpace pp ⊥ n) (_ : w.Good x),
      actualFront pp x.val) := by
  eff_intro' n w x h
  eff_obtain B l := (find_base hc) w.1 w.2.1
  · eff
  · eff
  eff_obtain Z z := (saturate hc) n _ w.2.2.2 h.2.2.2 1
  · eff
  · eff
  · eff
  · eff
  obtain ⟨R,H,r,e⟩ := hc.specified _ _ _ _ h B l Z z
  eff_use B
  eff_use EFI.of (Σ i, (w.2.1 i).val.obj.F)
  eff_use EFI.of (Fin w.1)
  eff_use R
  eff_split
  · rw [e]
    unfold blueprint
    eff
  · exact ⟨H,r⟩

theorem access [GeoSpaceTools] [SysKit pp] [WeakEnum] [Betti.StiffGeometry] :
    Access pp where
  semi_target := semi_target pp
  front := by
    eff_intro' n x h
    eff_obtain w hw := (find_witness pp) n x h
    · eff
    · eff
    eff_apply (actual_witness hc) n w x hw
    · eff
    · eff

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
