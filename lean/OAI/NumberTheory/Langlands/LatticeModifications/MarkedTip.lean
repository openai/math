module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oak
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Transport
public import OAI.NumberTheory.Langlands.LatticeModifications.GD

/-! # The tip of a key -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k} {A B : CommAlgCat.{0} k} {a : ℕ} {t l m : ℕ∞}

namespace oak.Fits

variable {c : isoJet p k n E l A} {j : isoJet p k n E t A}
    (h : Fits σ a c j) (b : (a : ℕ∞) + a ≤ t)

include h

lemma can_tip (b : (a : ℕ∞) + a ≤ t) :
    CanCarry ((reverse ..).app j) ((src ..).app c) :=
  canCarry (by rw [src_reverse_app]; exact h.bound.symm) b

def tip (b : (a : ℕ∞) + a ≤ t) : latSpace p k n E A :=
  carry _ _ (h.can_tip b)

lemma tip_ball : (ball p k n E a).mem (h.tip b) := by
  have w : Within a ((src ..).app c) ((src ..).app ((reverse ..).app j)) := by
    rw [src_reverse_app]; exact h.bound
  have w' := within_carry w (h.can_tip b) (canCarry_src _)
  rw [carry_src, tgt_reverse_app, h.std] at w'
  exact w'

lemma tip_map (φ : A ⟶ B) :
    (latSpace ..).map φ (h.tip b) = (h.map φ).tip b := by
  simp only [tip,map_carry]
  exact carry_congr ((reverse ..).naturality φ _).symm ((src ..).naturality φ _).symm _ _

variable (d : m + a + a ≤ t)

include d in
lemma can_stem : CanShift m ((reverse ..).app j) ((src ..).app c) :=
  ⟨a, by rw [src_reverse_app]; exact h.bound.symm, d⟩

def stem (d : m + a + a ≤ t) : isoJet p k n E m A :=
  shift m _ _ (h.can_stem d)

lemma src_stem : (src ..).app (h.stem d) = (src ..).app c := src_shift _

lemma tgt_stem : (tgt ..).app (h.stem d) = h.tip b := tgt_shift _

lemma stem_map (φ : A ⟶ B) :
    (isoJet ..).map φ (h.stem d) = (h.map φ).stem d := by
  simp only [stem,map_shift,← Hom.naturality]

lemma stem_eq {L x} (hj : j = ofGauge t L x⁻¹) :
    h.stem d = ofGauge m ((src ..).app c) x := by
  simp only [stem,hj,reverse_ofGauge,inv_inv,shift_ofGauge]

lemma tip_eq {L x} (hj : j = ofGauge t L x⁻¹) :
    h.tip b = (latSpace.ghostAc ..).act x ((src ..).app c) := by
  have d : (0 : ℕ∞) + a + a ≤ t := by rwa [zero_add]
  rw [← h.tgt_stem b d,h.stem_eq d hj,tgt_ofGauge]

end oak.Fits

variable (p k n σ a t l) in
def oak.tip (b : (a : ℕ∞) + a ≤ t) :
    oak p k n σ a t l ⟶ (ball p k n E a).space where
  app d := ⟨_,(fits d).tip_ball b⟩
  naturality φ d := Subtype.ext ((fits d).tip_map b φ).symm

end OAI.NumberTheory.Langlands.LatticeModifications
