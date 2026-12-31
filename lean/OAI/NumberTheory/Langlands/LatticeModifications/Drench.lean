module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedSocket
public import OAI.NumberTheory.Langlands.LatticeModifications.Jolt
import OAI.NumberTheory.Langlands.TeichMul
import OAI.NumberTheory.Langlands.LatticeModifications.TeichIso
public import OAI.NumberTheory.Langlands.LatticeModifications.JetW

/-! Congruence by Teichmüller depth, detecting contacts between lattice jets. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}


namespace Depth

open Langlands

def Wet (b : A) (h : teich p k n E l A) : Prop :=
  ∀ i, b ∣ teich.vector h i

variable (p) in
abbrev tube (b : A) :=
  Ideal.Quotient.mk (Ideal.span {Laurent.teich p b})

abbrev level (b : A) :=
  Gauge.map (n := n) (E := E) (tube p b)

omit [ZeroCast k p] [PerfectRing k p] in
lemma high (b : A) (g : Gauge n E (Laurent p A)) :
    level b g = 1 ↔
      ∀ e i j, Laurent.teich p b ∣ ((g e).val - 1) i j := by
  rw [funext_iff]
  refine forall_congr' fun e => ?_
  rw [Units.ext_iff]
  change (tube p b).mapMatrix (g e).val = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (tube p b).mapMatrix, ← map_sub, ← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun j =>
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

omit [ZeroCast k p] [PerfectRing k p] in
lemma weaker {b c : A} (h : b ∣ c) {g : Gauge n E (Laurent p A)}
    (hg : level c g = 1) : level b g = 1 :=
  (high ..).mpr fun e i j => (map_dvd _ h).trans ((high ..).mp hg e i j)


def float (h : teich p k n E l A) :=
  Gauge.map Laurent.of (teich.emitGauge h)

variable [PerfectRing A p]

omit [PerfectRing k p] in
lemma high_F (σ : Equiv.Perm E) {b : A} {g : Gauge n E (Laurent p A)}
    (hg : level b g = 1) : level (b^p) (Gauge.F σ g) = 1 := by
  refine (high ..).mpr fun e i j => ?_
  change _ ∣ (Laurent.frob.toRingHom.mapMatrix (g (σ.symm e)).val - 1) i j
  rw [← Laurent.frob_teich,← map_one Laurent.frob.toRingHom.mapMatrix,← map_sub]
  exact map_dvd Laurent.frob ((high ..).mp hg _ i j)

omit [PerfectRing k p] in
private lemma high_witt (b : A) (g : Gauge n E (WittVector p A)) :
    level b (Gauge.map Laurent.of g) = 1 ↔
      ∀ e i j d, b ∣ (((g e).val - 1) i j).digit d := by
  rw [high]
  refine forall_congr' fun e => forall_congr' fun i => forall_congr' fun j => ?_
  change Laurent.teich p b ∣ (Laurent.of.mapMatrix (g e).val - 1) i j ↔ _
  rw [← map_one Laurent.of.mapMatrix,← map_sub]
  generalize ((g e).val - 1) = M
  change _ ∣ Laurent.of (M i j) ↔ _
  constructor
  · rintro ⟨z,hz⟩ d
    rw [← Laurent.digit_of_nat,hz,Laurent.digit_teich_mul]; exact dvd_mul_right ..
  · intro h
    choose f hf using h
    obtain ⟨z,hz⟩ := WittVector.exists_digit (p := p) f
    rw [Laurent.teich_def]
    exact map_dvd _ ⟨z,WittVector.ext_digit fun d => by rw [WittVector.digit_teichmuller_mul,hz,hf]⟩


lemma Wet.high {b : A} {h : teich p k n E l A} (hw : Wet b h) :
    level b (float h) = 1 := by
  refine (high_witt ..).mpr fun e i j d => ?_
  change _ ∣ ((Teich.value p (teich.vector h) e - 1) i j).digit d
  rw [Teich.value_digit, Teich.pad]
  split
  · apply hw
  · apply dvd_zero

variable [Finite E] in
def shot (m : ℕ∞) (g : Gauge n E (Laurent p A)) :=
  ofGauge m (latSpace.std p n E A) (ghostGauge.rat g)

lemma rat_witt (g : Gauge n E (WittVector p A)) :
    ghostGauge.rat (Gauge.map Laurent.of g) =
      ghostGauge.pt (Gauge.map (algebraMap _ _) g) :=
  congrArg ghostGauge.pt (funext fun _ => Units.ext (Matrix.ext fun _ _ =>
    (IsScalarTower.algebraMap_apply _ (Laurent p A) _ _).symm))

lemma rat_float (h : teich p k n E l A) :
    ghostGauge.rat (float h) = Bearing.swing.app h := by
  rw [float,rat_witt,Bearing.swing_perfect]

variable [Finite E]

lemma shot_witt (m : ℕ∞) (g : Gauge n E (WittVector p A)) :
    shot m (Gauge.map Laurent.of g) = wjet m g := by
  rw [shot,rat_witt, ← Lats.pt_std,ofGauge_pt]
  rfl

omit [Finite E] in
lemma truncate (m : ℕ∞) (g h : Gauge n E (WittVector p A)) :
    wjet m g = wjet m h ↔ ∀ e i j (d : ℕ), (d : ℕ∞) < m →
      (((g e).val - 1) i j).digit d = (((h e).val - 1) i j).digit d := by
  rw [wjet_eq,funext_iff]
  refine forall_congr' fun e => ?_
  rw [Units.ext_iff]
  let t : WittVector p A →+* JetRing p m A := JetRing.of
  change (t.mapMatrix (g e).val = t.mapMatrix (h e).val) ↔ _
  rw [← sub_left_inj (a := t.mapMatrix (1 : Matrix (Fin n) (Fin n) _)), ← map_sub,← map_sub,
     ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => JetRing.ext_iff.trans ?_
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  simp only [t, RingHom.mapMatrix_apply, Matrix.map_apply, JetRing.coeff_of, ← WittVector.digit_pow]
  exact (powMulEquiv A _).injective.eq_iff


lemma shot_mul {m : ℕ∞} {g h : Gauge n E (Laurent p A)} (z)
    (e : shot m g = shot m h) : shot m (z*g) = shot m (z*h) := by
  let f (j : isoJet p k n E m A) := follow j (ofGauge m _ (ghostGauge.rat z))
    (src_ofGauge ((tgt ..).app j) _).symm
  simpa only [f,shot,map_mul,follow_ofGauge] using congrArg f e

lemma integral {m : ℕ∞} {g : Gauge n E (Laurent p A)}
    (h : (tgt ..).app (shot m g) = latSpace.std p n E A) :
    ∃ z, Gauge.map Laurent.of z = g := by
  have h' : (tgt ..).app (shot ⊤ g) = latSpace.std p n E A := by
    rw [shot,tgt_ofGauge] at *; exact h
  obtain ⟨z,hz⟩ := exists_wjet (by simp) (src_ofGauge ..) h'
  rw [← shot_witt] at hz
  refine ⟨z, ghostGauge.rat_injective ?_⟩
  simp only [shot] at hz
  simpa only [fullGauge_ofGauge] using congrArg (fullGauge ..).app hz

omit [Finite E] in
lemma digits (x : teich p k n E l A) (e i j d) :
    ((((teich.emitGauge x) e).val - 1) i j).digit d =
      Teich.pad (teich.vector x) e i j d :=
  Teich.value_digit ..

lemma detect {b : A} {x : teich p k n E l A} {a d : Gauge n E (Laurent p A)}
    (e : shot l (a * float x) = shot l d)
    (hh : level b a = level b d) : Wet b x := by
  have w := shot_mul a⁻¹ e
  rw [inv_mul_cancel_left,float,shot_witt] at w
  obtain ⟨z,hz⟩ := integral (m := l) (g := a⁻¹*d) (by rw [← w,tgt_wjet])
  have h : level b (Gauge.map Laurent.of z) = 1 := by rw [hz,map_mul,map_inv,hh,inv_mul_cancel]
  rw [high_witt] at h
  rw [← hz,shot_witt,truncate] at w
  rintro ⟨r,i,j,n⟩
  specialize h r i j n
  rwa [← w r i j n (Nat.cast_lt.mpr n.isLt),digits,Teich.pad,dite_eq_left n.isLt] at h

end Depth
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch

