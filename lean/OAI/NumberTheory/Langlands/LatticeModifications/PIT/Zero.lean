module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frost
public import OAI.NumberTheory.Langlands.Scald

/-! Elementary splitting of nonnegative limits for frost. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped _root_.Topology

variable {I : Type} {s : Station I}
include s

lemma Station.polar {c d : I → ℝ} {factor : I → ℝ} (hn : ∀ i, 0 ≤ factor i)
    (h : ∀ i, 0 ≤ c i) (k : ∀ i, 0 ≤ d i) {m : I → Marker}
    (z : Tendsto (fun i => factor i * (c i + d i) / s.unit m i) s.U.f (𝓝 0)) :
    Tendsto (fun i => factor i * c i / s.unit m i) s.U.f (𝓝 0) ∧
      Tendsto (fun i => factor i * d i / s.unit m i) s.U.f (𝓝 0) := by
  have p (i) : 0 ≤ s.unit m i := ((s.s i).unit_pos _).le
  constructor
  · exact squeeze_zero (fun i => div_nonneg (mul_nonneg (hn i) (h i)) (p i))
      (fun i => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (k i)) (hn i)) (p i)) z
  · exact squeeze_zero (fun i => div_nonneg (mul_nonneg (hn i) (k i)) (p i))
      (fun i => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h i)) (hn i)) (p i)) z

lemma glacial {M : Machine I} {p : Lamps M}
    (h : ∀ {A m}, s.Subzero A m → ∀ {r : ∀ i, Slip M i}, Auth s A r →
      Tendsto (fun i => (p i).factor * (p i).eye.scald ((r i).map (A i)) /
        s.unit m i) s.U.f (𝓝 0)) :
    Glacial s p :=
  fun {_ _} c {_} a => Station.polar (fun i => (p i).pos.le)
    (fun _ => (len _).nonneg _) (fun _ => (len _).nonneg _) (h c a)

lemma Station.melts {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)]
    {A B : ∀ i, L i} {factor : I → ℝ} {m : I → Marker}
    (hn : ∀ i, 0 ≤ factor i)
    (h : Tendsto (fun i => factor i * rdist (A i) (B i) / s.unit m i) s.U.f (𝓝 0)) :
    s.Melts factor m A B :=
  Station.polar hn (fun _ => gap_nonneg ..) (fun _ => gap_nonneg ..) h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
