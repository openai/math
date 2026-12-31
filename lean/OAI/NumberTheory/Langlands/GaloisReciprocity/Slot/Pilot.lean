module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Wire
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rep.AmpWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CutBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-!
# Running wiring at microscopic widths

Setup for extracting spans using amplified representatives. A single
name (pilot) holds the ambient choices made once. This file treats the
coefficient bundles of the slot systems.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

variable {R : Arith} {P : PrimePlaces R} {t : Terrain} {L : ℝ}

structure Pilot (t : Terrain) (P : PrimePlaces R) (L : ℝ) where
  u : ℕ → ℝ
  triple : ∃ D E F : Tiny t L u, (∀ n, Next (D.cell n) (E.cell n)) ∧
    (∀ n, Next (E.cell n) (F.cell n))
  pos (n) : 0 < u n
  small : Tendsto u atTop (𝓝 0)
  H : ℕ → R.Bundle
  neutral (n) : (H n).Neutral
  rank (n) : (H n).rank = (u n)⁻¹
  r : ℕ → Nat.Primes
  escape (q) : ∀ᶠ n in atTop, r n ≠ q
  w (n) : Wire t P L (u n)
  good (n) : (w n).Good (r n)
  U : UFrame ℕ
  free : U.f ≤ atTop
  p : Passage U (fun _ => R) R
  m : Map R R
  diag : Diagonal p m
  br (q) : PlaceBridge p (fun _ => P.place q) (P.place q)
  hv (q) : m.place (P.place q) = P.place q
  nt : NeutralTensor R

namespace Pilot

variable (r : Pilot t P L) {A A' B B' : ETape P L}

lemma mul_width (c : ℝ) (n) : (r.H n).rank * (c * r.u n) = c := by
  rw [r.rank, mul_comm c, inv_mul_cancel_left₀ (r.pos n).ne']

abbrev coeffs (A : ETape P L) (n) := A.T (r.u n)

lemma mul_rank_coeff (hA : A.Valid) (n) :
    (r.H n).rank * (r.coeffs A n).rank = A.mult := by
  rw [coeffs, hA.rank (r.pos n).le, r.mul_width]

lemma neutral_amp_coeff (hA : A.Valid) (n) : ((r.H n).tensor (r.coeffs A n)).Neutral :=
  r.nt.tensor (r.neutral n) (hA.neutral (r.pos n).le)

lemma ui_coeff (hA : A.Valid) : UI r.U (fun n => (r.H n).tensor (r.coeffs A n)) :=
  UI.of_neutral ⟨A.mult, Eventually.of_forall fun n =>
    ((R.rank_tensor ..).trans (r.mul_rank_coeff hA n)).le⟩
    (Eventually.of_forall (r.neutral_amp_coeff hA))

open Classical in
def N (A : ETape P L) : R.Bundle :=
  if h : ETape.Valid A then r.p.lim (r.ui_coeff h) else R.unit

def rep (hA : A.Valid) : Rep r.p r.H (r.coeffs A) (r.N A) :=
  ⟨by rw [N, dite_eq_left hA]; exact r.p.bridge (r.ui_coeff hA)⟩

lemma neutral_N (hA : A.Valid) : (r.N A).Neutral :=
  (r.rep hA).bridge.neutral (Eventually.of_forall (r.neutral_amp_coeff hA))

lemma rank_N (hA : A.Valid) : (r.N A).rank = A.mult := by
  exact tendsto_nhds_unique ((r.rep hA).tendsto_rank.congr (r.mul_rank_coeff hA)) tendsto_const_nhds

lemma coeff_backing (hA : A.Valid) {x : Glyph t A} {ρ c} (hc : x.Backing .full ρ c) :
    ∃ z, (r.rep hA).Cut (fun n => c (r.u n)) z ∧ (r.N A).Clear z ∧ rk z = ρ := by
  have h : ∀ᶠ n in r.U.f, (0 : ℝ) ≤
      ((r.H n).tensor (r.coeffs A n)).d ((tLeft (r.H n).gen).sub (c (r.u n))) := by
    refine Eventually.of_forall fun n => ?_
    have hc' : ((0 : ℝ) : EReal) ≤ (r.coeffs A n).d (c (r.u n)) := by
      rw [EReal.coe_zero]
      exact (hc.clear (r.pos n).le).ge
    simpa only [mul_zero] using Bundle.le_d_tLeft (r.neutral n) hc'
  obtain ⟨z,hz⟩ := (r.rep hA).bridge.exists_Cut_of_tight (tight_of_bdd _ 0 h)
  have hz' : (r.rep hA).Cut (fun n => c (r.u n)) z := hz
  refine ⟨z,hz', le_antisymm ((r.neutral_N hA).nonpos _) ?_, ?_⟩
  · simpa only [EReal.coe_zero] using hz.le_d h
  · refine tendsto_nhds_unique hz'.tendsto_rk (tendsto_const_nhds.congr fun n => ?_)
    rw [hc.length (r.pos n).le, r.mul_width]

abbrev mix (A B : ETape P L) := plus P r.m (r.N B) A

abbrev series (A B : ETape P L) (X : t.Frame L) (w : ℝ) (n) :=
  (r.coeffs B n).tensor (A.S X w)

abbrev slot (A) (hB : B.Valid) (X : t.Frame L) (w : ℝ) :
    Rep r.p r.H (r.series A B X w) ((r.mix A B).S X w) :=
  (r.rep hB).tensor (r.diag.bridge _)

variable {X X' : t.Frame L} {w w' : ℝ}

lemma slot_mor (hB : B.Valid) (f : Mor (A.S X w).obj (A'.S X' w').obj) :
    (r.slot A hB X w).mor (r.slot A' hB X' w') (fun n => (r.coeffs B n).obj ◁ₐ f) =
      (r.N B).obj ◁ₐ r.m.c.map f := by
  unfold slot
  rw [Rep.mor_tensor, Rep.mor_aid, r.diag.mor]

lemma slot_res (hB : B.Valid) (X X' : t.Frame L) :
    (r.slot A hB X 0).mor (r.slot A hB X' 0)
      (fun n => (r.coeffs B n).obj ◁ₐ A.res X' X 0) =
      (r.mix A B).res X' X 0 :=
  r.slot_mor hB _

lemma slot_rad (hB : B.Valid) (q) (X : t.Frame L) :
    (r.slot A hB X w).mor (r.slot A hB X w')
      (fun n => (A.amplify (r.coeffs B n)).radS q X w' w) =
      (r.mix A B).radS q X w' w :=
  r.slot_mor hB _

lemma slot_mor_left (hB : B.Valid) (hB' : B'.Valid)
    (f : ∀ n, Mor (r.coeffs B n).obj (r.coeffs B' n).obj) :
    (r.slot A hB X w).mor (r.slot A hB' X w)
      (fun n => f n ▷ₐ (A.S X w).obj) =
      (r.rep hB).mor (r.rep hB') f ▷ₐ r.m.c (A.S X w).obj := by
  unfold slot
  rw [Rep.mor_tensor, r.diag.mor, AF.map_aid]

lemma slot_cut (hB : B.Valid) (D : (A.S X w).Cut) :
    (r.slot A hB X w).Cut (fun n => (tLeft (r.coeffs B n).gen).sub D)
      (home P r.m (r.N B) A X w D) :=
  Rep.Cut_tensor_right _ _ (r.diag.cut ..)

lemma slot_fixed (hB : B.Valid)
    {D : ∀ n, (r.series A B X 0 n).Cut} {d : ((r.mix A B).S X 0).Cut}
    (hd : (r.slot A hB X 0).Cut D d)
    (hD : ∀ᶠ n in r.U.f, Fixed (A.amplify (r.coeffs B n)) X 0 (D n)) :
    Fixed (r.mix A B) X 0 d := by
  intro p q w hw
  have h (k) : (r.slot A hB X w).Cut
      (fun n => ((A.amplify (r.coeffs B n)).radSG k X 0 w).pull (D n))
      (((r.mix A B).radSG k X 0 w).pull d) := by
    have h' := hd.pull (r.slot A hB X w)
      (fun n => (A.amplify (r.coeffs B n)).radS k X 0 w)
    rw [slot_rad] at h'
    exact h'
  exact (h p).eq (h q) (hD.mono fun _ hi => hi p q hw)

variable [GoodModelAPI]

lemma slot_cross (hB : B.Valid) (q) (X X' : t.Frame L) (a b) :
    (r.slot A hB X 0).winMor (r.slot A hB X' 0) (r.br q)
      (fun n => (A.amplify (r.coeffs B n)).cross q X' X 0 a b) =
      (r.mix A B).cross q X' X 0 a b :=
  Rep.winMor_rgt _ _ r.diag (r.hv q) (A.cross q X' X 0 a b)

lemma slot_win (hB : B.Valid) (q a b)
    (D : Sb (P.reduce q a b (A.S X w).obj)) :
    (r.slot A hB X w).win (r.br q)
      (fun n => (P.place q).rgt a b (r.coeffs B n) (A.S X w) D) =
      spot P r.m (r.N B) A X w q a b D :=
  Rep.win_rgt _ _ r.diag (r.hv q) D

end Pilot

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
