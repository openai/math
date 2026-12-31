module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.API

/-!
# Matrices and connectivity
-/

@[expose] public section

noncomputable section

/-! ## Pole bounds, degree, and action on matrices -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {V k R S : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]
variable [CommRing R] [PerfectRing R p] [ZeroCast R p]
variable [CommRing S] [PerfectRing S p] [ZeroCast S p]

@[simp]
lemma frob_zero (x : Laurent p R) : frob 0 x = x := by simp [frob]

lemma frob_add (a b : ℕ) (x : Laurent p R) : frob (a+b) x = frob a (frob b x) := by
  unfold frob; rw [pow_add]; rfl

lemma frob_succ (a : ℕ) (x : Laurent p R) :
    frob (a+1) x = Laurent.frob (frob a x) := by
  rw [Nat.add_comm, frob_add]
  simp [frob]

lemma digit_frob (a : ℕ) (x : Laurent p R) (i : ℤ) :
    (frob a x).digit i = x.digit i ^ p ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [frob_succ, Laurent.digit_frob, ih, pow_succ, pow_mul]

@[simp]
lemma ord_frob (a : ℕ) (x : Laurent p R) : (frob a x).ord = x.ord := by
  induction a with
  | zero => simp
  | succ a ih => rw [frob_succ, Laurent.ord_frob, ih]

@[simp]
lemma fil_frob {a : ℕ} {x : Laurent p R} {i : ℤ} : (frob a x).Fil i ↔ x.Fil i := by
  rw [← Laurent.le_ord_iff, ord_frob, Laurent.le_ord_iff]

lemma map_frob (a : ℕ) (f : R →+* S) (x : Laurent p R) :
    Laurent.map f (frob a x) = frob a (Laurent.map f x) :=
  Laurent.ext_digit fun i => by simp only [Laurent.digit_map, digit_frob, map_pow]

section
omit [PerfectRing R p] [ZeroCast R p] [PerfectRing S p] [ZeroCast S p]

lemma gmap_val (f : Laurent p R →+* Laurent p S) (g : GroupMat n p R) :
    (gmap f g).val = f.mapMatrix g.val := rfl

lemma gmap_apply (f : Laurent p R →+* Laurent p S) (g : GroupMat n p R) (i j) :
    (gmap f g).val i j = f (g.val i j) := rfl

lemma gmap_det (f : Laurent p R →+* Laurent p S) (g : GroupMat n p R) :
    (gmap f g).val.det = f g.val.det := (f.map_det _).symm

lemma gauge_map_apply (f : Laurent p R →+* Laurent p S)
    (x : Frames n p V R) (v) : Gauge.map f x v = gmap f (x v) := rfl

end

lemma map_gfrob (a : ℕ) (f : R →+* S) (g : GroupMat n p R) :
    gmap (Laurent.map f) (gmap (frob a) g) = gmap (frob a) (gmap (Laurent.map f) g) :=
  Units.ext <| Matrix.ext fun i j => map_frob a f (g.val i j)

variable {m m' : ℤ}

namespace Size

variable {A B : Mat n p R}

lemma mono (h : Size m A) (le : m ≤ m') : Size m' A :=
  fun i j => (h i j).weaken (neg_le_neg le)

lemma zero : Size m (0 : Mat n p R) := fun _ _ => Laurent.zero_fil _

lemma one : Size 0 (1 : Mat n p R) := by
  intro i j
  by_cases i=j <;> simp [Matrix.one_apply, *]

lemma neg (h : Size m A) : Size m (-A) := fun i j => (h i j).neg

lemma add (h : Size m A) (h' : Size m B) : Size m (A+B) :=
  fun i j => (h i j).add (h' i j)

lemma sub (h : Size m A) (h' : Size m B) : Size m (A-B) :=
  fun i j => (h i j).sub (h' i j)

lemma mul (h : Size m A) (h' : Size m' B) : Size (m+m') (A*B) := by
  intro i j
  rw [Matrix.mul_apply, neg_add]
  exact Laurent.fil_sum fun k _ => (h i k).mul (h' k j)

lemma map (h : Size m A) (f : R →+* S) :
    Size m ((Laurent.map f).mapMatrix A) := fun i j => (h i j).map f

lemma frob (h : Size m A) (a : ℕ) :
    Size m ((ADLV.frob a).mapMatrix A) := fun i j => fil_frob.mpr (h i j)

lemma integral_det (h : Size 0 A) : A.det.Fil 0 := by
  choose w hw using fun i j => Laurent.fil_zero_iff.mp (by simpa using h i j)
  have e : Laurent.of.mapMatrix (Matrix.of w) = A := Matrix.ext hw
  rw [← e, ← RingHom.map_det]
  exact Laurent.fil_of _

end Size

namespace Bound

variable {g g' : GroupMat n p R}

lemma mono (h : Bound m g) (le : m ≤ m') : Bound m' g :=
  ⟨h.1.mono le, h.2.mono le⟩

lemma one : Bound 0 (1 : GroupMat n p R) := ⟨Size.one, Size.one⟩

lemma inv (h : Bound m g) : Bound m g⁻¹ := ⟨h.2, h.1⟩

lemma mul (h : Bound m g) (h' : Bound m' g') : Bound (m+m') (g*g') :=
  ⟨h.1.mul h'.1, (h'.2.mul h.2).mono (add_comm m' m).le⟩

lemma map (h : Bound m g) (f : R →+* S) : Bound m (gmap (Laurent.map f) g) :=
  ⟨h.1.map f, h.2.map f⟩

lemma frob (h : Bound m g) (a : ℕ) : Bound m (gmap (ADLV.frob a) g) :=
  ⟨h.1.frob a, h.2.frob a⟩

end Bound

variable [IsDomain R]

lemma ord_det (g : GroupMat n p R) : g.val.det.ord = degree g := by
  have hne : g.val.det ≠ 0 := (g.isUnit.map Matrix.detMonoidHom).ne_zero
  obtain ⟨d, hd⟩ := Laurent.exists_ord_eq hne
  simp [degree, hd]

@[simp]
lemma degree_one : degree (1 : GroupMat n p R) = 0 := by simp [degree]

lemma degree_mul (g h : GroupMat n p R) : degree (g*h) = degree g + degree h := by
  apply WithTop.coe_injective
  rw [← ord_det, Units.val_mul, Matrix.det_mul, Laurent.ord_mul,
    WithTop.coe_add, ord_det, ord_det]

@[simp]
lemma degree_inv (g : GroupMat n p R) : degree g⁻¹ = - degree g :=
  eq_neg_of_add_eq_zero_left (by rw [← degree_mul, inv_mul_cancel, degree_one])

lemma Size.degree_nonneg {g : GroupMat n p R} (h : Size 0 g.val) : 0 ≤ degree g := by
  rw [← WithTop.coe_le_coe, ← ord_det, Laurent.le_ord_iff]
  exact h.integral_det

lemma Bound.degree_eq_zero {g : GroupMat n p R} (h : Bound 0 g) : degree g = 0 :=
  le_antisymm (by simpa using h.2.degree_nonneg) h.1.degree_nonneg

@[simp]
lemma degree_frob (a : ℕ) (g : GroupMat n p R) : degree (gmap (frob a) g) = degree g := by
  apply WithTop.coe_injective
  rw [← ord_det, gmap_det, ord_frob, ord_det]

@[simp]
lemma degree_map [IsDomain S] (f : R →+* S) (g : GroupMat n p R) :
    degree (gmap (Laurent.map f) g) = degree g := by
  have h (x : GroupMat n p R) : degree x ≤ degree (gmap (Laurent.map f) x) := by
    rw [← WithTop.coe_le_coe, ← ord_det, ← ord_det, gmap_det]
    exact Laurent.ord_le_ord_map f _
  exact le_antisymm (by simpa using h g⁻¹) (h g)

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV

/-! ## Transport and bookkeeping of chains -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {V k R S : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]
variable [CommRing R] [PerfectRing R p] [ZeroCast R p]
variable [CommRing S] [PerfectRing S p] [ZeroCast S p]

variable [IsDomain R] [IsDomain S] {D : Diagram V}

namespace Step

variable {w : ℤ} {g h : GroupMat n p R}

lemma right (s : Step w g h) {g' h'} (pg : Bound 0 (g⁻¹ * g')) (ph : Bound 0 (h⁻¹ * h')) :
    Step w g' h' := by
  constructor
  · intro hw
    rw [show g'⁻¹ * h' = (g⁻¹ * g')⁻¹ * (g⁻¹ * h) * (h⁻¹ * h') by group]
    exact (pg.2.mul (s.forward hw)).mul ph.1
  · intro hw
    rw [show h'⁻¹ * g' = (h⁻¹ * h')⁻¹ * (h⁻¹ * g) * (g⁻¹ * g') by group]
    exact (ph.2.mul (s.backward hw)).mul pg.1
  · have p := pg.degree_eq_zero
    have q := ph.degree_eq_zero
    rw [degree_mul, degree_inv] at p q
    exact (by omega : degree h' - degree g' = degree h - degree g).trans s.degree_diff

lemma left (s : Step w g h) (z : GroupMat n p R) : Step w (z*g) (z*h) where
  forward hw := by simpa using s.forward hw
  backward hw := by simpa using s.backward hw
  degree_diff := by rw [degree_mul, degree_mul, add_sub_add_left_eq_sub, s.degree_diff]

lemma map (s : Step w g h) (f : R →+* S) :
    Step w (gmap (Laurent.map f) g) (gmap (Laurent.map f) h) where
  forward hw := by
    rw [← map_inv, ← map_mul]; exact (s.forward hw).map f
  backward hw := by
    rw [← map_inv, ← map_mul]; exact (s.backward hw).map f
  degree_diff := by simpa only [degree_map] using s.degree_diff

end Step

variable {a b : ℤ}

/-- Symmetry of the diagram. -/
def Fixed (D : Diagram V) (z : Frames n p V R) : Prop :=
  ∀ v, gmap (frob (D.twist v)) (z v) = z (D.s v)

omit [IsDomain R] [IsDomain S] in
lemma Fixed.map {z : Frames n p V R} (h : Fixed D z) (f : R →+* S) :
    Fixed D (Gauge.map (Laurent.map f) z) := fun v => by
  rw [gauge_map_apply, ← map_gfrob, h v]
  rfl

namespace Good

variable {x y : Frames n p V R}

omit [IsDomain R] in
lemma mono (h : Good D a x) (le : a ≤ b) : Good D b x :=
  ⟨fun v => (h.bound v).mono le, h.step⟩

lemma congr (h : Good D a x) (hy : ∀ v, Bound 0 ((x v)⁻¹ * y v)) : Good D a y where
  bound v := by simpa using (h.bound v).mul (hy v)
  step v := (h.step v).right (by rw [← map_inv, ← map_mul]; exact (hy v).frob _) (hy _)

lemma left (h : Good D b x) {z : Frames n p V R} (fz : Fixed D z)
    (bz : ∀ v, Bound a (z v)) : Good D (a+b) (z*x) where
  bound v := (bz v).mul (h.bound v)
  step v := by rw [Pi.mul_apply, map_mul, fz v]; exact (h.step v).left _

lemma map (h : Good D b x) (f : R →+* S) : Good D b (Gauge.map (Laurent.map f) x) where
  bound v := (h.bound v).map f
  step v := by rw [gauge_map_apply, ← map_gfrob]; exact (h.step v).map f

end Good

namespace Reach

variable {x y : Frames n p V k} {w : Window k R}

omit [IsDomain R] in
lemma refl (h : Good D a x) : Reach D w a x x :=
  .gauge h fun _ => by rw [inv_mul_cancel]; exact Bound.one

lemma endpoints (h : Reach D w a x y) :
    Good D a x ∧ Good D a y ∧ (∀ v, degree (x v) = degree (y v)) := by
  induction h with
  | gauge hx hy =>
    refine ⟨hx, hx.congr hy, fun v => ?_⟩
    have q := (hy v).degree_eq_zero
    rw [degree_mul, degree_inv] at q
    omega
  | path z hz =>
    exact ⟨hz.map _, hz.map _, fun v => by simp only [gauge_map_apply, degree_map]⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, fun v => (ih.2.2 v).symm⟩
  | trans _ _ i j => exact ⟨i.1, j.2.1, fun v => (i.2.2 v).trans (j.2.2 v)⟩

omit [IsDomain R] in
lemma mono (h : Reach D w a x y) (le : a ≤ b) : Reach D w b x y := by
  induction h with
  | gauge hx hy => exact .gauge (hx.mono le) hy
  | path z hz => exact .path z (hz.mono le)
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

end Reach

section

omit [IsDomain R] [IsDomain S]
variable {f : R →+* S} {g : S →+* R}

lemma map_map_id (h : ∀ z, g (f z) = z) (z : Laurent p R) :
    Laurent.map g (Laurent.map f z) = z :=
  Laurent.ext_digit fun i => by rw [Laurent.digit_map, Laurent.digit_map, h]

lemma gmap_gmap_id (h : ∀ z, g (f z) = z) (x : GroupMat n p R) :
    gmap (Laurent.map g) (gmap (Laurent.map f) x) = x :=
  Units.ext <| Matrix.ext fun i j => map_map_id h (x.val i j)

lemma gauge_map_map_id (h : ∀ z, g (f z) = z) (x : Frames n p V R) :
    Gauge.map (Laurent.map g) (Gauge.map (Laurent.map f) x) = x :=
  funext fun v => gmap_gmap_id h (x v)

end

lemma Reach.left {x y : Frames n p V k} {w : Window k R}
    (h : Reach D w b x y) {z : Frames n p V k}
    (fz : Fixed D z) (bz : ∀ v, Bound a (z v)) : Reach D w (a+b) (z*x) (z*y) := by
  induction h with
  | gauge hx hy =>
    refine .gauge (hx.left fz bz) fun v => ?_
    simpa using hy v
  | path x hx =>
    have t := Reach.path (w := w) _
      (hx.left (fz.map w.base) fun v => (bz v).map w.base)
    rwa [map_mul, map_mul, gauge_map_map_id w.left_base, gauge_map_map_id w.right_base] at t
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
