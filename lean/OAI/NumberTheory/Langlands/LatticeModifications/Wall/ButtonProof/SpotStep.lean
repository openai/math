module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Whole
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import Mathlib.RingTheory.Henselian
import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw

/-! # Divided tests detect box passage -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "ι" => algebraMap A D
local notation "J" => F.osc.depth
open Gauge Coset
variable {n : ℕ} {E : Type} {a s t : ℝ}
variable (F)

abbrev Peers (t : ℝ) (x y : Gauge n E D) :=
  Close (J t) (mk A x) (mk A y)

lemma peers_iff (x y : Gauge n E D) :
    Peers F t x y ↔ ∃ b, Congr (J t) (x⁻¹ * y) (Gauge.map ι b) := by
  rw [Peers, close_mk]
  simp only [Congr,map_mul,map_inv]
  exact exists_congr fun _ => eq_comm.trans (inv_mul_eq_iff_eq_mul).symm

lemma whole_peer (x y : Gauge n E D) (h : Peers F t x y) (e i j) :
    Whole F t (matrix (x⁻¹ * y) e i j) := by
  obtain ⟨b,hb⟩ := (peers_iff ..).mp h
  exact ⟨matrix b e i j, congr_iff.mp hb e i j⟩

lemma peer_of_whole (x y : Gauge n E D) (ha : 0 < a) (le : a ≤ t)
    (c : Congr (J a) x y) (h : ∀ e i j, Whole F t (matrix (x⁻¹ * y) e i j)) :
    Peers F t x y := by
  choose b hb using h
  let B : MatFamily n E A := fun e => Matrix.of (b e)
  let q := Ideal.Quotient.mk ((J a).comap ι)
  have c' : Congr (J a) (x⁻¹ * y) (Gauge.map ι 1) := by
    simpa using (Congr.refl _ (x⁻¹)).mul c.symm
  have one : MatFamily.map q B = MatFamily.map q (matrix 1) := by
    ext e i j
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_comap,map_sub]
    simpa only [sub_sub_sub_cancel_left] using!
      sub_mem (congr_iff.mp c' e i j) (F.osc.depth_anti le (hb e i j))
  have loc : IsLocalHom q := by
    unfold q
    rw [F.osc.comap_depth]
    exact isLocalHom_of_le_jacobson_bot _ (bracket_le_jacobson
      (div_pos ha (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))))
  have unit : IsUnit B := (Step.isUnit_map loc).mp (by simp [one])
  obtain ⟨u,hu⟩ := Step.exists_gauge unit
  refine (peers_iff ..).mpr ⟨u, congr_iff.mpr ?_⟩
  rw [matrix_map,hu]
  exact hb

variable {F}
lemma peer_step (S : Step n E) (z : Dˣ) (T : Tag G.p F.K) (hz : z.val = ι T.α)
    (x y x' y' : Gauge n E D) (hx : x' = x * S.diag z) (hy : y' = y * S.diag z)
    (h : Peers F t x y)
    (ha : 0 < a) (le : a ≤ t)
    (c : Congr (J a) x' y')
    (spot : ∀ i : S.UpperIdx,
      let e := matrix (x'⁻¹ * y') S.factor i.1 i.2
      Whole F t (ι T.α * e) → Whole F t e) :
    Peers F t x' y' := by
  refine peer_of_whole _ _ _ ha le c (fun e i j => ?_)
  have across : S.Across (ι T.α) (matrix (x⁻¹ * y)) (matrix (x'⁻¹ * y')) := by
    rw [← hz, Step.across_iff_diag,hx,hy,mul_inv_rev]
    simp [mul_assoc]
  obtain ⟨f,g⟩ := S.across_iff_entries.mp across e i j
  have b := whole_peer F x y h e i j
  by_cases hi : S.High e i <;> by_cases hj : S.High e j <;>
    simp only [hi,hj,ite_true,ite_false,one_mul,mul_one] at f g
  · rwa [← g]
  · obtain rfl := S.factor_of_mixed hi hj
    exact spot (⟨i,hi⟩, ⟨j,hj⟩) (by simpa using f.symm ▸ b)
  · rw [← g]
    exact b.smul _
  · rwa [f]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
