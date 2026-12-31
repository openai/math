module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Mix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Snapshot

/-!
# The tensor ticket induction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Combinatorics.Langlands

open MeasureTheory Set ArithmeticIntersections.Reel BLine

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

def Playbill.join (X Y : Playbill (S A)) : Playbill (S A) :=
  ⟨X.display ⊔ Y.display, X.fee + Y.fee⟩

abbrev poster (x : S A) : Playbill (S A) := ⟨x,0⟩

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- At a classical center, for radius R there, using charge with factor r. -/
def Performs (T : Theater K S) (z : K) (R r : ℝ) (o : S A)
    (X : K → Playbill (S A)) :=
  ∀ μ c, Shield R R c μ →
  T.Ticket z μ o (X z).display (c * r * (X z).fee)
    (fun x => (X x).display) (fun x => c * r * (X x).fee)

variable {T : Theater K S} {R r p : ℝ} {z : K}
    {o : S A} {s : S B} {X X' : K → Playbill (S A)} {Y : K → Playbill (S B)}

lemma Performs.crop (t : T.Filmed) (h : (X z).display ≤ o)
    (g : T.Crop (fun x => (X x).display) (fun x => r * (X x).fee)) :
    Performs T z R r o X := by

  intro μ c H
  have hh : (X z).display ≤ shift o 0 := by simpa
  have hi : μ.real (Ioi (-0)) ≤ c := by simpa using H.tail
  simpa only [mul_assoc,gap_self,sub_zero] using t (x := z) g hh hi

lemma Performs.ticket (h : Performs T z R r o X) {a} (ha : a ≤ R) :
    T.Ticket z (Measure.dirac a) o (X z).display (r * (X z).fee)
      (fun x => (X x).display) (fun x => r * (X x).fee) := by
  have j : Shield R R 1 (Measure.dirac a) :=
    ⟨inferInstance, by simpa, measureReal_le_one⟩
  simpa only [one_mul] using h _ _ j

lemma Performs.poster (t : T.Pass) {u : K → S A} (h : T.Lit u) (g : T.Pos u) :
    Performs T z R r o (fun x => poster (u x)) := by
  intro μ c _
  simpa [Crop.poster] using! t.pass (W := univ) (x := z) (μ := μ) (r := o) (e := u z) h g

lemma Performs.act (t : T.Pass) (h : Performs T z R r o X) (i : A.Iso B) :
    Performs T z R r (S.act i o) (fun x => (X x).act i) :=
  fun μ c g => t.act i (h μ c g)

lemma Performs.join (t : T.Pass) (h : Performs T z R r o X)
    (k : Performs T z R r o X') :
    Performs T z R r o (fun x => (X x).join (X' x)) := by
  intro μ c g
  simp only [Playbill.join,mul_add]
  exact t.sup (h _ _ g) (k _ _ g)

lemma Performs.mul (t : T.Pass) (h : Performs T z R r o X)
    (k : Performs T z R p s Y)
    (hx : Thin R r o (X z).display) (hy : Thin R p s (Y z).display) :
    Performs T z R (r*p) (S.mul o s) (fun x => (X x).mul (Y x)) := by
  intro μ c g
  have xr := g.conv hy.shield
  have yr := g.conv hx.shield
  rw [add_zero] at xr yr
  have i := h _ _ xr
  have j := k _ _ yr
  rw [show c*p*r = c*(r*p) by ring] at i
  rw [show c*r*p = c*(r*p) by ring] at j
  simp only [Playbill.mul,mul_add]
  exact t.tensor i j

lemma Performs.wpsh (t : T.Pass) {g : K → S A} (hg : T.Pos g)
    {X : K → Playbill (S A)}
    (h : ∀ z, pt z ∈ T.U →
      ∃ o R, Performs T z R r o X ∧ shift o (-R) ≤ g z) :
    WPSHOn T.U (fun x => rk ((X x).display ⊔ g x) + r * (X x).fee) := by
  apply t.tensor_wpsh hg
  intro z hz
  obtain ⟨o,R,q,e⟩ := h z hz
  exact ⟨-R,o,e,q.ticket (by simp)⟩

lemma Close.join {e e' : ℝ} {X Y X' Y' : Playbill (S A)}
    (h : Close R r e o X X') (k : Close R r e' o Y Y') :
    Close R r (e+e') o (X.join Y) (X'.join Y') where
  forward := by
    rw [mul_add]
    exact (gap_sup₂_left ..).trans <| add_le_add
      ((gap_anti_right (sup_le_sup le_sup_left le_rfl) _).trans h.forward)
      ((gap_anti_right (sup_le_sup le_sup_right le_rfl) _).trans k.forward)
  backward := by
    rw [mul_add]
    exact (gap_sup₂_left ..).trans <| add_le_add
      ((gap_anti_right (sup_le_sup le_sup_left le_rfl) _).trans h.backward)
      ((gap_anti_right (sup_le_sup le_sup_right le_rfl) _).trans k.backward)
  fee := by
    simp only [Playbill.join]
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add h.fee k.fee)

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
