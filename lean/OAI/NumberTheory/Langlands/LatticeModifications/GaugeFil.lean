module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import OAI.NumberTheory.Langlands.Witt.Laurent.Fil

/-!
# Filtration and Frobenius on families of matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E D : Type}
variable {R S : Type} [CommRing R] [CommRing S]

/-- Shift fields/rings and factors. -/
def MatFamily.shiftEquiv (s : E ≃ D) (f : R ≃+* S) :
    MatFamily n E R ≃+* MatFamily n D S where
  __ := MatFamily.shiftMap s f.toRingHom
  invFun := MatFamily.shiftMap s.symm f.symm.toRingHom
  left_inv x := by
    ext e i j
    change f.symm (f (x (s.symm (s e)) i j)) = _
    simp
  right_inv x := by
    ext d i j
    change f (f.symm (x (s (s.symm d)) i j)) = _
    simp

/-- Shift fields/rings and factors. -/
def Gauge.shiftEquiv (s : E ≃ D) (f : R ≃+* S) :
    Gauge n E R ≃* Gauge n D S where
  __ := Gauge.shiftMap s f.toRingHom
  invFun := Gauge.shiftMap s.symm f.symm.toRingHom
  left_inv x := Gauge.matrix_injective
    ((MatFamily.shiftEquiv s f).symm_apply_apply (Gauge.matrix x))
  right_inv x := Gauge.matrix_injective
    ((MatFamily.shiftEquiv s f).apply_symm_apply (Gauge.matrix x))

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {a b d : ℤ}

/-- Pass to rational Witt vectors. -/
abbrev MatFamily.laurent : MatFamily n E (WittVector p R) →+* MatFamily n E (Laurent p R) :=
  MatFamily.map Laurent.of

/-- Pass to rational Witt vectors. -/
abbrev Gauge.laurent : Gauge n E (WittVector p R) →* Gauge n E (Laurent p R) :=
  Gauge.map Laurent.of

@[simp] lemma Gauge.matrix_laurent (x : Gauge n E (WittVector p R)) :
    Gauge.matrix (Gauge.laurent x) = MatFamily.laurent (Gauge.matrix x) := rfl

variable [PerfectRing R p] [ZeroCast R p]

namespace MatFamily

lemma laurent_injective :
    Function.Injective (laurent (n := n) (E := E) (p := p) (R := R)) :=
  map_injective Laurent.of_injective

/-- p-adic filtration on families. -/
def Fil (x : MatFamily n E (Laurent p R)) (a : ℤ) : Prop :=
  ∀ e i j, (x e i j).Fil a

variable {x y z : MatFamily n E (Laurent p R)}

lemma Fil.weaken (hx : x.Fil b) (h : a ≤ b) : x.Fil a :=
  fun e i j => (hx e i j).weaken h

lemma Fil.neg (hx : x.Fil a) : (-x).Fil a :=
  fun e i j => (hx e i j).neg

lemma Fil.add (hx : x.Fil a) (hy : y.Fil a) : (x+y).Fil a :=
  fun e i j => (hx e i j).add (hy e i j)

lemma Fil.sub (hx : x.Fil a) (hy : y.Fil a) : (x-y).Fil a :=
  fun e i j => (hx e i j).sub (hy e i j)

lemma Fil.symm (hx : (x-y).Fil a) : (y-x).Fil a := by simpa using hx.neg

lemma Fil.trans (hx : (x-y).Fil a) (hy : (y-z).Fil a) : (x-z).Fil a := by
  simpa using hx.add hy

@[simp] lemma zero_fil (a : ℤ) : (0 : MatFamily n E (Laurent p R)).Fil a :=
  fun _ _ _ => Laurent.zero_fil a

lemma Fil.mul (hx : x.Fil a) (hy : y.Fil b) : (x*y).Fil (a+b) := by
  intro e i j
  rw [Pi.mul_apply, Matrix.mul_apply]
  exact Laurent.fil_sum (fun _ _ => (hx _ _ _).mul (hy _ _ _))

lemma fil_laurent (x : MatFamily n E (WittVector p R)) : (laurent x).Fil 0 :=
  fun _ _ _ => Laurent.fil_of _

lemma fil_zero_iff : x.Fil 0 ↔ ∃ u, laurent u = x := by
  constructor
  · intro h
    choose u hu using fun e i j => Laurent.fil_zero_iff.mp (h e i j)
    refine ⟨fun e => Matrix.of (u e), ?_⟩
    ext e i j
    exact hu e i j
  · rintro ⟨u, rfl⟩; exact fil_laurent _

@[simp] lemma one_fil : (1 : MatFamily n E (Laurent p R)).Fil 0 :=
  fil_zero_iff.mpr ⟨1, map_one _⟩


lemma Fil.map [PerfectRing S p] [ZeroCast S p] (hx : x.Fil a) (f : R →+* S) :
    (MatFamily.map (Laurent.map f) x).Fil a :=
  fun e i j => (hx e i j).map f

lemma fil_smul_pz :
    (Laurent.pz p R a • x).Fil b ↔ x.Fil (b-a) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => Laurent.fil_pz_mul

lemma exists_fil [Finite E] (x : MatFamily n E (Laurent p R)) : ∃ a, x.Fil a := by
  choose a ha using fun ij : E × Fin n × Fin n => (x ij.1 ij.2.1 ij.2.2).exists_fil
  obtain ⟨b, hb⟩ := (Set.finite_range a).bddBelow
  exact ⟨b, fun e i j => (ha (e,i,j)).weaken (hb (Set.mem_range_self _))⟩

end MatFamily

namespace Gauge

lemma laurent_injective :
    Function.Injective (laurent (n := n) (E := E) (p := p) (R := R)) :=
  map_injective Laurent.of_injective

/-- Both matrix and inverse have entries of order at least `-d`. -/
def Bounded (x : Gauge n E (Laurent p R)) (d : ℤ) : Prop :=
  (matrix x).Fil (-d) ∧ (matrix x⁻¹).Fil (-d)

variable {x y : Gauge n E (Laurent p R)}

lemma Bounded.weaken (hx : x.Bounded a) (h : a ≤ b) : x.Bounded b :=
  ⟨hx.1.weaken (neg_le_neg h), hx.2.weaken (neg_le_neg h)⟩

lemma Bounded.inv (hx : x.Bounded a) : x⁻¹.Bounded a :=
  ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

lemma Bounded.mul (hx : x.Bounded a) (hy : y.Bounded b) : (x*y).Bounded (a+b) := by
  constructor
  · rw [map_mul, neg_add]
    exact hx.1.mul hy.1
  · rw [mul_inv_rev, map_mul, add_comm, neg_add]
    exact hy.2.mul hx.2

lemma bounded_laurent (x : Gauge n E (WittVector p R)) : (laurent x).Bounded 0 := by
  rw [Bounded, neg_zero, ← map_inv]
  exact ⟨MatFamily.fil_laurent (matrix x), MatFamily.fil_laurent (matrix x⁻¹)⟩

lemma bounded_zero_iff : x.Bounded 0 ↔ ∃ u, laurent u = x := by
  constructor
  · rw [Bounded, neg_zero, MatFamily.fil_zero_iff, MatFamily.fil_zero_iff]
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have huv : u * v = 1 := MatFamily.laurent_injective (by simp [hu, hv])
    have hvu : v * u = 1 := MatFamily.laurent_injective (by simp [hu, hv])
    exact ⟨ofMatrix u v huv hvu, matrix_injective hu⟩
  · rintro ⟨u, rfl⟩; exact bounded_laurent _

@[simp] lemma one_bounded : (1 : Gauge n E (Laurent p R)).Bounded 0 :=
  bounded_zero_iff.mpr ⟨1, map_one _⟩

lemma exists_bounded [Finite E] (x : Gauge n E (Laurent p R)) : ∃ d, x.Bounded d := by
  obtain ⟨a, ha⟩ := (matrix x).exists_fil
  obtain ⟨b, hb⟩ := (matrix x⁻¹).exists_fil
  exact ⟨-min a b, ha.weaken (by omega), hb.weaken (by omega)⟩

lemma Bounded.map [PerfectRing S p] [ZeroCast S p] (hx : x.Bounded a) (f : R →+* S) :
    (Gauge.map (Laurent.map f) x).Bounded a := by
  rw [Bounded, ← map_inv]
  exact ⟨hx.1.map f, hx.2.map f⟩

end Gauge

variable (s : Equiv.Perm E)

/-- Frobenius operator with factor permutation. -/
def MatFamily.F : MatFamily n E (Laurent p R) ≃+* MatFamily n E (Laurent p R) :=
  MatFamily.shiftEquiv s Laurent.frob

/-- Frobenius operator with factor permutation. -/
def Gauge.F : Gauge n E (Laurent p R) ≃* Gauge n E (Laurent p R) :=
  Gauge.shiftEquiv s Laurent.frob

namespace MatFamily

lemma F_entry (x : MatFamily n E (Laurent p R)) (e i j) :
    F s x e i j = Laurent.frob (x (s.symm e) i j) := rfl

@[simp] lemma fil_F (x : MatFamily n E (Laurent p R)) :
    (F s x).Fil a ↔ x.Fil a := by
  simp only [Fil, F_entry, Laurent.fil_frob]
  constructor
  · intro h e
    simpa using h (s e)
  · exact fun h e => h _

lemma F_map [PerfectRing S p] [ZeroCast S p] (f : R →+* S)
    (x : MatFamily n E (Laurent p R)) :
    F s (map (Laurent.map f) x) = map (Laurent.map f) (F s x) := by
  ext e i j
  change Laurent.frob (Laurent.map f (x (s.symm e) i j)) =
    Laurent.map f (Laurent.frob (x (s.symm e) i j))
  exact Laurent.ext_digit fun _ => by simp

end MatFamily


namespace Gauge

@[simp] lemma matrix_F (x : Gauge n E (Laurent p R)) :
    matrix (F s x) = MatFamily.F s (matrix x) := rfl

@[simp] lemma bounded_F (x : Gauge n E (Laurent p R)) :
    (F s x).Bounded d ↔ x.Bounded d := by
  unfold Bounded
  rw [← map_inv, matrix_F, matrix_F, MatFamily.fil_F, MatFamily.fil_F]

lemma F_map [PerfectRing S p] [ZeroCast S p] (f : R →+* S)
    (x : Gauge n E (Laurent p R)) :
    F s (map (Laurent.map f) x) = map (Laurent.map f) (F s x) :=
  matrix_injective (MatFamily.F_map s f (matrix x))

lemma laurent_shiftMap_pfrob (x : Gauge n E (WittVector p R)) :
    laurent (shiftMap s (WittVector.map (pfrob R p)) x) = F s (laurent x) := by
  apply matrix_injective
  ext e i j
  exact (Laurent.frob_of (matrix x (s.symm e) i j)).symm

omit [PerfectRing R p] [ZeroCast R p] in
lemma laurent_map (f : R →+* S) (x : Gauge n E (WittVector p R)) :
    laurent (map (WittVector.map f) x) = map (Laurent.map f) (laurent x) := by
  apply matrix_injective
  ext e i j
  exact (Laurent.map_of f (matrix x e i j)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
