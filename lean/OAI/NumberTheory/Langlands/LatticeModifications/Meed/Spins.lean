module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair

/-! # Iterated semilinear action -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat Matrix Hasse

variable {p n : ℕ} [Fact p.Prime] {A B : Type}
  [CommRing A] [ZeroCast A p] [PerfectRing A p]
  [CommRing B] [ZeroCast B p] [PerfectRing B p]
  {g h : MatUnit n (Ghost p A)} {L M : Lat p n A}

variable (g h)

abbrev matMap (f : A →+* B) := MatUnit.map (n := n) (Ghost.map (p := p) f)
abbrev phi (i : ℤ) := matMap (p := p) (n := n) (pfrobPow A p i)

lemma phi_add (i j : ℤ) : phi (i+j) g = phi i (phi j g) := by
  unfold phi matMap
  rw [pfrobPow_add, Ghost.map_comp]
  rfl

lemma phi_zero : phi 0 g = g := by
  unfold phi matMap
  rw [pfrobPow_zero, Ghost.map_id]
  rfl

lemma map_phi (f : A →+* B) (i : ℤ) : matMap f (phi i g) = phi i (matMap f g) := by
  unfold phi matMap
  change MatUnit.map ((Ghost.map f).comp _) g =
    MatUnit.map ((Ghost.map _).comp _) g
  rw [← Ghost.map_comp, ← Ghost.map_comp]
  congr 3
  exact RingHom.ext (map_pfrobPow p i f)

/-- Matrix of repeated negative action. -/
def spin : ℕ → MatUnit n (Ghost p A)
  | 0 => 1
  | i+1 => g * phi (-1) (spin i)

lemma map_spin (f : A →+* B) (i : ℕ) : matMap f (spin g i) = spin (matMap f g) i := by
  induction i with
  | zero => simp [spin]
  | succ i ih => rw [spin, spin, map_mul, map_phi, ih]

lemma spin_one : spin g 1 = g := by simp [spin]

/-- Re-express g under k. -/
def turn (k g : MatUnit n (Ghost p A)) :=
  k * g * (phi (-1) k)⁻¹

lemma turn_mul (k l) : turn (k*l) g = turn k (turn l g) := by
  simp [turn, mul_assoc]

lemma turn_id : turn 1 g = g := by simp [turn]

lemma map_turn (k) (f : A →+* B) :
    matMap f (turn k g) = turn (matMap f k) (matMap f g) := by simp [turn, map_phi]

lemma turn_spin (k) (i : ℕ) :
    spin (turn k g) i = k * spin g i * (phi (-(i:ℤ)) k)⁻¹ := by
  induction i with
  | zero => simp [spin, phi_zero]
  | succ i ih =>
    rw [spin, spin, ih, map_mul, map_mul, map_inv, ← phi_add,
        show -1+(-(i:ℤ)) = -((i+1:ℕ):ℤ) by omega]
    simp [turn, mul_assoc]

variable (L)

def pair (g : MatUnit n (Ghost p A)) (L : Lat p n A) (i : ℕ) : Pair p i n A :=
  ⟨L, spin g i⟩

lemma map_pair (f : A →+* B) (i) :
    (pair g L i).map f = pair (matMap f g) (L.map f) i :=
  Pair.ext rfl (map_spin _ f i)

def reach (g : MatUnit n (Ghost p A)) (L : Lat p n A) (i : ℕ) :=
  (pair g L i).N

lemma reach_def (i) :
    reach g L i = Lat.gauge (spin g i) (L.map (pfrobPow A p (-(i:ℤ)))) := rfl

lemma reach_zero : reach g L 0 = L := by simp [reach_def, spin]

lemma reach_one : reach g L 1 = Lat.gauge g (L.map (pfrobPow A p (-1))) := by
  rw [reach_def, spin_one]; rfl

lemma reach_succ (i) : reach g L (i+1) = reach g (reach g L i) 1 := by
  rw [reach_def, spin, reach_one, reach_def, Lat.map_gauge, ←Lat.map_comp, ←pfrobPow_add,
      ← Lat.gauge_mul, show -((i+1:ℕ):ℤ) = -1 + -(i:ℤ) by omega]

lemma reach_comm (i) : reach g (reach g L 1) i = reach g (reach g L i) 1 := by
  induction i with
  | zero => simp [reach_zero]
  | succ i ih => rw [reach_succ _ _ i, ih, ← reach_succ g L i]

lemma turn_arrow (k) (i) :
    (pair g L i).Arrow (pair (turn k g) (Lat.gauge k L) i) k := by
  refine ⟨rfl, ?_, fun v _ => ?_⟩
  · change Lat.gauge k (reach g L i) = reach (turn k g) (Lat.gauge k L) i
    rw [reach_def, reach_def, turn_spin, Lat.map_gauge, ← Lat.gauge_mul, ← Lat.gauge_mul]
    rw [inv_mul_cancel_right]
  · unfold Pair.backGauge
    simp [pair, turn_spin, phi, matMap]

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
