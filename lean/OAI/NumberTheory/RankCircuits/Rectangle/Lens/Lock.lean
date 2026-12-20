module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Side

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} {X Y Z : Cabin P}

lemma lock_coat (h : X.j < Y.j) {d g : ℕ}
    (l : d + P.e Y.j * (X.m + Y.m) ≤ P.e Y.j * g) :
    P.pp^g ◉ X.lock Y ≤ P.uu^d ◉ X.lock Y := by
  have b : P.pi ∈ box (P.U ^ P.e Y.j) (P.X Y.j) := by
    rw [box_comm]; exact P.pi_in Y.j
  have a : P.pi ∈ box (P.U ^ P.e Y.j) (P.X X.j) := by
    rw [box_comm]
    exact box_mono dvd_rfl (pow_dvd_pow _ (P.e_anti h.le)) (P.pi_in X.j)
  obtain ⟨k,dk,mk⟩ := room_left (P.e_pos _) l
  rw [lock, ← P.cut_shift _ (P.pp_pow g), ← P.cut_shift _ (P.uu_pow d)]
  apply P.cut_order
  rw [box_comm]
  refine box_mono (pow_dvd_pow _ dk) dvd_rfl ?_
  rw [pow_mul]
  exact (coat_pow b _).ins_pow _ a k g (by omega)

variable [IsGalois ℚ K] {f n : ℕ}

/-- If n slabs of size f cover Y, power X.m + n is deep in the high slit. -/
lemma slit_upper (h : X.j < Y.j) (s : P.e Y.j * f ≤ P.e X.j) (l : Y.m ≤ f * n) :
    P.pp^(X.m + n) ◉ Y.lat ≤ Y.slit X := by
  rw [lat, ← P.cut_shift _ (P.pp_pow _)]

  apply P.cut_order
  refine box_mono (pow_dvd_pow _ l) dvd_rfl ?_
  rw [pow_mul]
  exact box_pow (by rw [P.box_hi h f s]; exact box_right _ _) (by omega)

lemma slit_lower (h : X.j < Y.j) (s : P.e Y.j * f ≤ P.e X.j) (l : Y.m ≤ f * n) :
    Y.slit X ≤ P.pp^(X.m - n) ◉ Y.lat := by
  rcases le_total X.m n with mn|mn
  · rw [Nat.sub_eq_zero_of_le mn,pow_zero,shift_one]
    exact P.cut_lat ..
  rw [lat, ← P.cut_shift _ (P.pp_pow _)]
  apply P.cut_order
  refine box_mono (pow_dvd_pow _ l) dvd_rfl ?_
  rw [pow_mul]
  exact box_pow (by rw [← P.box_hi h f s]; exact box_right _ _) (by omega)

end Cabin
end OAI.NumberTheory.RankCircuits.Square
