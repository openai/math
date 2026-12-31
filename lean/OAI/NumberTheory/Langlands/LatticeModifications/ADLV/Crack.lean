module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Upper
import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Interpolate

/-!
# A deformation to trimmed paths
-/

@[expose] public section

noncomputable section

/-! ## Rectangle steps -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def Rect (k : ℕ) (A : Mat n p R) : Prop :=
  ∀ ⦃i j⦄, ¬cross k i j → A i j = 0

namespace Rect

variable {A B : Mat n p R} {k : ℕ}

lemma map (a : Rect k A) (f : Laurent p R →+* Laurent p S) :
    Rect k (f.mapMatrix A) :=
  fun _ _ h => by simp [a h]

lemma product_zero (a : Rect k A) (b : Rect k B) : A * B = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases ir : cross k i r
  · rw [b (by unfold cross at *; omega : ¬cross k r j), mul_zero]
  · rw [a ir, zero_mul]

lemma mul_upper (a : Rect k A) {g : GroupMat n p R} (u : Upper g) :
    Rect k (A * g.val) := by
  intro i j ij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases ir : cross k i r
  · have : j < r := by unfold cross at *; omega
    rw [u.below this, mul_zero]
  · rw [a ir, zero_mul]

def bump (a : Rect k A) : GroupMat n p R where
  val := 1 + A
  inv := 1 - A
  val_inv := by simp [mul_sub, add_mul, a.product_zero a]
  inv_val := by simp [sub_mul, mul_add, a.product_zero a]

lemma bump_val (a : Rect k A) : a.bump.val = 1 + A := rfl

lemma bump_inv_val (a : Rect k A) : (a.bump⁻¹).val = 1 - A := rfl

lemma bump_upper (a : Rect k A) : Upper a.bump := by
  intro i j lt
  change j < i at lt
  simp [bump_val, lt.ne', a (by unfold cross; omega : ¬cross k i j)]

lemma bump_diag (a : Rect k A) (i) : a.bump.val i i = 1 := by
  simp [bump_val, a (by unfold cross; omega : ¬cross k i i)]

lemma bump_det (a : Rect k A) : a.bump.val.det = 1 := by
  rw [a.bump_upper.det]
  simp [bump_diag]

lemma map_bump (a : Rect k A) (f : Laurent p R →+* Laurent p S) :
    gmap f a.bump = (a.map f).bump := by
  apply Units.ext
  simp only [gmap_val, bump_val, map_add, map_one]

lemma gap (a : Rect k A) (b : Rect k B) (g h : GroupMat n p R) :
    ((a.bump * g)⁻¹ * (b.bump * h)).val =
      (g⁻¹ * h).val + (g⁻¹).val * (B - A) * h.val := by
  have e : (a.bump⁻¹ * b.bump).val = 1 + (B - A) := by
    rw [Units.val_mul, bump_inv_val, bump_val, sub_mul, one_mul, mul_add,
      a.product_zero b, mul_one]
    abel
  rw [mul_inv_rev, mul_assoc, ← mul_assoc _ b.bump, ← mul_assoc]
  simp only [Units.val_mul] at e ⊢
  rw [e, mul_add, mul_one, add_mul]

end Rect

namespace Upper

variable {g : GroupMat n p R}

/-- Rectangular shear trimmed from a matrix. -/
def notch (u : Upper g) (k) :=
  (g.val - (u.trim k).val) * ((u.trim k)⁻¹).val

lemma rect (u : Upper g) (k) : Rect k (u.notch k) := by
  refine Rect.mul_upper ?_ (u.trim_upper k).inv
  intro i j h
  simp [trim_val, slit_apply, h]

lemma recover (u : Upper g) (k) : (u.rect k).bump * u.trim k = g := by
  apply Units.ext
  rw [Units.val_mul, Rect.bump_val, add_mul, one_mul,
    notch, mul_assoc]
  simp

end Upper

variable [PerfectRing R p] [ZeroCast R p]

lemma Upper.size_notch {g : GroupMat n p R} (u : Upper g)
    {m} (b : Bound m g) (k) : Size (2*m) (u.notch k) :=
  (two_mul m).symm ▸ (b.1.sub (b.trim u k).1).mul (b.trim u k).2

variable {A B A' B' : Mat n p R} {k : ℕ}

lemma Rect.bound {m} (hm : 0 ≤ m) (a : Rect k A) (s : Size m A) :
    Bound m a.bump :=
  ⟨(Size.one.mono hm).add s, (Size.one.mono hm).sub s⟩

lemma Size.smul {m} (s : Size m A) {c : Laurent p R} (hc : c.Fil 0) :
    Size m (c • A) := fun i j => (hc.mul (s i j)).weaken (by omega)

lemma Rect.interpolate {g h : GroupMat n p R}
    (s : Size 0 (g⁻¹ * h).val)
    {a : Rect k A} {b : Rect k B}
    (t : Size 0 ((a.bump * g)⁻¹ * (b.bump * h)).val)
    {c : Laurent p R} (hc : c.Fil 0) (rel : B' - A' = c • (B - A))
    (a' : Rect k A') (b' : Rect k B') :
    Size 0 ((a'.bump * g)⁻¹ * (b'.bump * h)).val := by
  have e := t.sub s
  rw [a.gap, add_sub_cancel_left] at e
  rw [a'.gap, rel, mul_smul_comm, smul_mul_assoc]
  exact s.add (e.smul hc)

lemma degree_bump [IsDomain R] (a : Rect k A) : degree a.bump = 0 := by
  simp [degree, a.bump_det]

lemma Step.interpolate [IsDomain R] {g h : GroupMat n p R} {w : ℤ}
    (s : Step w g h)
    {a : Rect k A} {b : Rect k B}
    (t : Step w (a.bump * g) (b.bump * h))
    {c : Laurent p R} (hc : c.Fil 0) (rel : B' - A' = c • (B - A))
    (a' : Rect k A') (b' : Rect k B') :
    Step w (a'.bump * g) (b'.bump * h) where
  forward hw := Rect.interpolate (s.forward hw) (t.forward hw) hc rel a' b'
  backward hw := Rect.interpolate (s.backward hw) (t.backward hw) hc
    (by simpa [smul_sub] using congrArg Neg.neg rel) b' a'
  degree_diff := by simp [degree_mul, degree_bump, s.degree_diff]

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV

/-! ## Cracking a triangular path along a cut -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {V k R S : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]
variable [CommRing R] [PerfectRing R p] [ZeroCast R p]
variable [CommRing S] [PerfectRing S p] [ZeroCast S p]

lemma map_matrix_frob (a : ℕ) (f : R →+* S) (A : Mat n p R) :
    (Laurent.map f).mapMatrix ((frob a).mapMatrix A) =
      (frob a).mapMatrix ((Laurent.map f).mapMatrix A) :=
  Matrix.ext fun i j => map_frob a f (A i j)

def bumps {ℓ : ℕ} {X : V → Mat n p R} (r : ∀ v, Rect ℓ (X v)) : Frames n p V R :=
  fun v => (r v).bump

omit [PerfectRing R p] [ZeroCast R p] [PerfectRing S p] [ZeroCast S p] in
lemma map_bumps {ℓ : ℕ} {X : V → Mat n p R} (r : ∀ v, Rect ℓ (X v))
    (f : Laurent p R →+* Laurent p S) :
    Gauge.map f (bumps r) = bumps (fun v => (r v).map f) :=
  funext fun v => (r v).map_bump f

variable [IsDomain R] {D : Diagram V} {m q : ℤ} {ℓ : ℕ}

lemma Good.deform (hq : 0 ≤ q)
    {x : Frames n p V R} (g : Good D m x)
    {X Y : V → Mat n p R} {r : ∀ v, Rect ℓ (X v)}
    (h : Good D m (bumps r * x))
    (s : ∀ v, Rect ℓ (Y v)) (b : ∀ v, Size q (Y v))
    {c : V → Laurent p R} (hc : ∀ v, (c v).Fil 0)
    (rel : ∀ v, Y (D.s v) - (frob (D.twist v)).mapMatrix (Y v) =
      c (D.s v) • (X (D.s v) - (frob (D.twist v)).mapMatrix (X v))) :
    Good D (q+m) (bumps s * x) where
  bound v := ((s v).bound hq (b v)).mul (g.bound v)
  step v := by
    have t := h.step v
    simp only [Pi.mul_apply, bumps, map_mul, Rect.map_bump] at t ⊢
    exact (g.step v).interpolate t (hc _) (rel v) _ _

variable [Finite V] [IsAlgClosed k]

lemma open_rect (w : Window k R) (d : D.Sound) (hq : 0 ≤ q)
    {x : Frames n p V k} (g : Good D m x)
    {X : V → Mat n p k} {r : ∀ v, Rect ℓ (X v)}
    (b : ∀ v, Size q (X v)) (h : Good D m (bumps r * x)) :
    ∃ (U : V → Mat n p k) (u : ∀ v, Rect ℓ (U v)),
      (∀ v, Size q (U v)) ∧ Fixed D (bumps u) ∧
      Reach D w (q+m) (bumps r * x) (bumps u * x) := by
  obtain ⟨c, Y, hc, lc, byd, ry, rel, z⟩ := Interpolate.matrix w d X b

  have s v : Rect ℓ (Y v) := fun _ _ e => z _ _ (fun v => r v e) v
  let L := Laurent.map (p := p) w.left
  refine ⟨_, fun v => (s v).map L, fun v => (byd v).map w.left, ?_, ?_⟩
  · intro v
    have t := congrArg L.mapMatrix (rel v)
    have vanish (A : Mat n p R) : L.mapMatrix (c (D.s v) • A) = 0 := by
      ext i j
      change Laurent.map w.left (c _ * A i j) = 0
      rw [map_mul, lc, zero_mul]
    rw [map_sub, map_matrix_frob, vanish, sub_eq_zero] at t
    unfold bumps
    rw [Rect.map_bump]
    apply Units.ext
    rw [Rect.bump_val, Rect.bump_val]
    exact congrArg (1 + ·) t.symm
  · have hm := h.map w.base
    rw [map_mul, map_bumps] at hm
    simp only [map_sub, map_matrix_frob] at rel
    have e := (g.map w.base).deform hq hm s byd hc rel
    have pth := Reach.path (w := w) _ e
    rw [map_mul, map_mul, gauge_map_map_id w.left_base, gauge_map_map_id w.right_base,
      map_bumps] at pth
    have right : Gauge.map (Laurent.map w.right) (bumps s) = bumps r := by
      rw [map_bumps]
      funext v
      apply Units.ext
      simp only [bumps, Rect.bump_val, ry]
    rw [right] at pth
    exact pth.symm

/-- Reverse-induction step: to connect an upper path to a target fixed
by moderate rectangular bumps, trim the path first. -/
lemma restore (w : Window k R) (d : D.Sound) (hm : 0 ≤ m) (mq : m ≤ q)
    {x y : Frames n p V k} (h : Good D m x) (u : ∀ v, Upper (x v)) (ℓ : ℕ)
    (fixed : ∀ v {A : Mat n p k} (r : Rect ℓ A), Size (2*m) A →
      Bound 0 ((y v)⁻¹ * (r.bump * y v)))
    (t : Reach D w q (fun v => (u v).trim ℓ) y) :
    Reach D w (2*m+q) x y := by
  have e : bumps (fun v => (u v).rect ℓ) * (fun v => (u v).trim ℓ) = x :=
    funext fun v => (u v).recover ℓ
  have nn : 0 ≤ 2*m := by omega
  obtain ⟨U, r, b, f, a⟩ := open_rect w d nn (h.trim u ℓ) (r := fun v => (u v).rect ℓ)
    (fun v => (u v).size_notch (h.bound v) ℓ) (by rw [e]; exact h)
  rw [e] at a
  refine (a.mono (by omega)).trans ?_
  refine (t.left f (fun v => (r v).bound nn (b v))).trans ?_
  exact .symm (.gauge (t.endpoints.2.1.mono (by omega)) fun v => fixed v (r v) (b v))

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
