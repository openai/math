module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pad
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page.Rise
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Slip
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Shore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Casting simultaneous high and low certificates
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {X Y : L.Spool}
variable (P : Page X) (F U : Pattern L.Z) (S : Set L.Z) (c : L.Z → ℝ) (b : ℝ)

@[expose] public section

def lat (z) := (Bundle.form (P.slot z)).reframe (P.frame z)

def cast (i : Wrap P.base X) (z) := i.inv ≫ₐ P.plot z

variable {P F U S c b}

omit [SecondCountableTopology T.K] in
lemma slot_rank (z) : Bundle.rank (P.slot z) = X.h.rank := (P.frame z).rank

end
open TorsionLength
variable {P F U S c b}

set_option backward.isDefEq.respectTransparency.types false in
omit [SecondCountableTopology T.K] in
public lemma Budget.pad (h : P.Budget S c b) {A} (j : Wrap A Y) (hy : Y.h.rank = 1) :
    (P.pad j).Budget S c b := by
  have yr : (X.tensor Y).h.rank = X.h.rank :=
    (L.H.rank_tensor X.gen Y.gen).trans (by change X.h.rank * Y.h.rank = _; rw [hy,mul_one])
  constructor
  · rw [yr]
    exact (L.H.rank_tensor _ _).trans (by
      change Bundle.rank P.base * Bundle.rank A = _
      rw [j.rank, hy, mul_one, h.rank])
  · intro z hz
    have d (V : L.H.B) (hv : Bundle.rank V = X.h.rank) :
        L.H.deg (L.H.obj (V ⊗ₒ A)) = X.h.rank * L.H.deg (L.H.obj A) + L.H.deg (L.H.obj V) := by
      change L.H.deg (Bundle.obj V ⊗ₒ Bundle.obj A) = _
      rw [L.H.deg_tensor, ← Bundle.rank_eq_rk, ← Bundle.rank_eq_rk, hv, j.rank, hy, mul_one]
      rfl
    erw [yr, d _ (slot_rank (P := P) z), d _ h.rank, add_sub_add_left_eq_sub]
    exact h.cost z hz

variable [L.BenchKit] {Ω : Wires.Claim L.ground} {i : Wrap P.base X}

lemma cast_stamp (hi : i.Strict) (h : P.Peak F U Ω S c)
    (k : ∀ r, r < X.h.rank → P.Pit U Ω r) :
    X.Stamp F U (P.cast i) ∧
      ∀ z, U z = 0 →
        L.wires.Capped (L.ground.D U z 1) (Ω z 1) (X.send X (P.cast i z)) := by
  apply Spool.Sings.stamp (Ω := Ω)
  · obtain ⟨Y,q,t,hq,ht,e⟩ := h.view
    have f (z) : P.cast i z = (i.inv ≫ₐ q) ≫ₐ t z := by rw [cast,e,Mor.seq_assoc]
    rw [funext f]
    exact ht.pre (.constant ((Bundle.StrictIso.inv hi).seq hq))
  · intro ε he
    obtain ⟨Y,Z,q,t,hr,hq,ht,g⟩ := k _ (sub_lt_self _ he)
    refine ⟨Y,Z,_,_,.constant (hq.seq (Bundle.StrictIso.hom hi)),ht,?_,sub_lt_iff_lt_add.mp hr⟩
    have f (z) : (q ≫ₐ i.hom) ≫ₐ P.cast i z ≫ₐ t z = q ≫ₐ P.plot z ≫ₐ t z := by
      rw [cast,Mor.seq_assoc,Mor.seq_assoc, ← Mor.seq_assoc i.hom,i.hom_inv,Mor.aid_seq]
    erw [funext f]
    exact g

public lemma cast_slip [L.Coffers] (t : L.transverse.Tariff) (hx : X.Pos)
    (hi : i.Strict) (h : P.Peak F U Ω S c)
    (k : ∀ r, r < X.h.rank → P.Pit U Ω r) (p : P.Budget S c b) :
    X.Slip P.lat S F U b where
  local_fee z _ := close_of_strict t (h.strict z)
  mixed := by
    obtain ⟨stamp,capped⟩ := cast_stamp hi h k
    refine ⟨_,(Bundle.form P.base).reframe i,stamp,fun z hz hu v hv => ?_⟩
    let u := i.trans (v.trans (P.frame z).symm)
    have eu : L.H.gen.map (P.eval z) = u.hom := by
      change _ = i.hom ≫ₐ v.hom ≫ₐ (P.frame z).inv
      rw [hv, cast, plot, Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv,
        Mor.seq_aid, ← Mor.seq_assoc, i.hom_inv,Mor.aid_seq]
    have credit : L.transverse.Credit (P.eval z) (c z) := by
      rw [← h.payment z hz hu]
      exact Coffers.cash hi (h.strict z) (capped z hu) (approx_pole L.transverse eu).1
    have w := credit.within eu
    rw [p.rank] at w
    have w := (Within.of_reframe t (show (Bundle.form P.base).reframe i = _ from rfl)).symm.trans t
      ((w.mono ((div_le_iff₀ hx).mpr (p.cost z hz))).trans t
        (Within.of_reframe t (show (Bundle.form (P.slot z)).reframe (P.frame z) = _ from rfl)))
    have e : i.symm.trans (u.trans (P.frame z)) = v :=
      IsoA.ext (by change i.inv ≫ₐ u.hom ≫ₐ _ = _; rw [hv,cast,plot,eu])
    rw [e,zero_add,add_zero] at w
    exact w

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page
