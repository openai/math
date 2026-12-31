module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil

/-! # Gauges near the identity -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
    {n : ℕ} {E : Type} {X Y : MatFamily n E (Laurent p R)}
    {H K : Gauge n E (Laurent p R)} {d m l : ℤ}

lemma of_near (h : (X-1).Fil 1) : ∃ H, matrix H = X ∧ H.Bounded 0 := by
  have hx : X.Fil 0 := by simpa using (h.weaken (by decide : (0:ℤ) ≤ 1)).add MatFamily.one_fil
  obtain ⟨x,rfl⟩ := MatFamily.fil_zero_iff.mp hx
  let l : ℕ := 1
  have e : MatFamily.map (JetRing.of (l := (l : ℕ∞))) x = 1 :=
    (MatFamily.trunc_eq_iff l x 1).mpr (by rw [map_one]; exact h) |>.trans (map_one _)
  have hu i : IsUnit (x i) := by
    rw [← JetRing.matrix_isUnit_of_iff (by simp [l] : 0 < (l : ℕ∞))]
    change IsUnit (MatFamily.map (JetRing.of (l := (l : ℕ∞))) x i)
    rw [e]
    exact isUnit_one
  exact ⟨laurent (fun i => (hu i).unit), rfl, bounded_laurent _⟩

lemma of_near_inverse (hX : X.Fil (-d)) (hY : Y.Fil (-d))
    (h : (X*Y-1).Fil 1) : ∃ H, matrix H = X ∧ H.Bounded d := by
  obtain ⟨K,e,hk⟩ := of_near h
  have g : X * (Y * matrix K⁻¹) = 1 := by rw [← mul_assoc, ← e, matrix_mul_matrix_inv]
  refine ⟨ofMatrix X _ g ?_, rfl, hX, ?_⟩
  · exact funext fun i => mul_eq_one_comm.mp (congrFun g i)
  · exact (hY.mul hk.2).weaken (by omega)

/-- Congruence to one. -/
@[expose] def Near (H : Gauge n E (Laurent p R)) (l : ℤ) : Prop :=
  (matrix H - 1).Fil l

lemma Near.weaken (h : H.Near m) (hle : l ≤ m) : H.Near l :=
  MatFamily.Fil.weaken h hle

lemma Near.bounded (h : H.Near l) (hl : 0 < l) : H.Bounded 0 := by
  obtain ⟨_,e,b⟩ := of_near (h.weaken (by omega))
  exact matrix_injective e ▸ b

lemma Near.inv (h : H.Near l) (hl : 0 < l) : H⁻¹.Near l := by
  have g := (h.bounded hl).2.mul h
  rw [mul_sub, matrix_inv_mul_matrix, mul_one, neg_zero, zero_add] at g
  exact g.symm

lemma Near.conj (h : H.Near l) (hk : K.Bounded d) :
    (K⁻¹ * H * K).Near (l-2*d) := by
  have g := (hk.2.mul h).mul hk.1
  rw [mul_sub, mul_one, sub_mul, matrix_inv_mul_matrix] at g
  unfold Near
  rw [map_mul,map_mul]
  exact g.weaken (by omega)

lemma near_mul_inv_of_fil (h : (matrix H - matrix K).Fil l) (hk : K.Bounded d) :
    (H * K⁻¹).Near (l-d) := by
  have g := h.mul hk.2
  rw [sub_mul, matrix_mul_matrix_inv] at g
  exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
