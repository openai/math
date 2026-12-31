module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Within.Distance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Latitude family with transported radix course
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.CoreScores] {X Y : L.Spool}

@[expose] public section

def windIso (X : L.Spool) (z : L.Z) (i : IsoA X.gen X.gen) : IsoA X.gen X.gen where
  hom := X.wind X z i.hom
  inv := X.wind X z i.inv
  hom_inv := by rw [← X.wind_seq, i.hom_inv, X.wind_aid]
  inv_hom := by rw [← X.wind_seq, i.inv_hom, X.wind_aid]

omit [SecondCountableTopology T.K] [L.CoreScores] in
def BoundedLat (X : L.Spool) (s : L.Z → Form X.gen) : Prop :=
  ∃ c, ∀ z, L.transverse.Within (s z) X.h.form (.refl _) (c * (z.scale+1))

/-- A controlled step from a constant latitude to a moving one,
using the relative wind on a single unary arrow. -/
def Course (X : L.Spool) (s : L.Z → Form X.gen) (p q : L.CompactPt → ℝ) (a : ℝ) : Prop :=
  X.BoundedLat s ∧ ∃ (i : IsoA X.gen X.gen) (F : Form X.gen),
    L.Trail X.h X.h p i.hom ∧ L.Trail X.h X.h q i.inv ∧
    ∀ z, L.transverse.Within F (s z) (X.windIso z i) (a * (z.scale+1))

variable {s : L.Z → Form X.gen} {p q : L.CompactPt → ℝ} {a : ℝ}

omit [SecondCountableTopology T.K] [L.CoreScores] in
lemma boundedLat_const {F : Form X.gen} {c}
    (h : L.transverse.Within F X.h.form (.refl _) c) :
    X.BoundedLat (fun _ => F) := by
  exact ⟨c,fun z => h.mono (le_mul_of_one_le_right h.nonneg
    (le_add_of_nonneg_left z.scale_pos.le))⟩

omit [SecondCountableTopology T.K] [L.CoreScores] in
lemma BoundedLat.tensor (t : L.transverse.Tariff) (h : X.BoundedLat s)
    {r} (k : Y.BoundedLat r) :
    (X.tensor Y).BoundedLat (fun z => (s z).tensor (r z)) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨c+d,fun z => ?_⟩
  have e := (h z).tensor t (k z)
  rw [IsoA.tensor_refl, Bundle.tensor_form, ← add_mul] at e
  exact e

lemma Course.wr [B.R.Spot] [L.WindowDepth] (t : L.transverse.Tariff)
    (h : X.Course s p q a) {G} (k : Y.BoundedLat (fun _ => G)) :
    (X.tensor Y).Course (fun z => (s z).tensor G) p q a := by
  obtain ⟨hb,i,F,hp,hq,h⟩ := h
  have hy := trail_of_strict Y.h.strict_aid
  refine ⟨hb.tensor t k, i.tensor (.refl _),F.tensor G,
    (hp.tensor hy).mono (add_zero p).ge,(hq.tensor hy).mono (add_zero q).ge,fun z => ?_⟩
  have e : (X.tensor Y).windIso z (i.tensor (.refl _)) = (X.windIso z i).tensor (.refl _) :=
    IsoA.ext ((X.wind_tensor X Y Y z i.hom (aid _)).trans (by rw [Y.wind_aid]; rfl))
  rw [e]
  exact (h z).wr t _

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool
