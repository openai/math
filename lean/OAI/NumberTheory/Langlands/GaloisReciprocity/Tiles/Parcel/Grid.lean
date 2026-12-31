module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Circle
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Sieve
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo

/-!
# Two grids, shifts and shears

Underlying grid z ∈ Z/(N*m); canonical ports to W × (Z/N) for
sensor, Z/m for pilot. Addition of 1/ℓ at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open ZMod


variable {n k : ℕ} [NeZero n] [NeZero k]

/-- Round to cells. -/
def roundPort (h : n ∣ k) : Port (circle n) (circle k) where
  get x := cell n (toAddCircle x)
  put x i := x + tooth k (i - cell n (toAddCircle x))
  get_put x i := by rw [cell_move_self h]; abel
  put_get x := by rw [sub_self, tooth_zero, add_zero]
  put_put x i j := by
    rw [cell_move_self h, add_assoc, ← tooth_add h]
    congr 2
    abel

@[simp] lemma roundPort_get (h : n ∣ k) (x : circle k) :
    (roundPort h).get x = cell n (toAddCircle x) := rfl

variable (W : Alphabet) (N m : ℕ) [NeZero N] [NeZero m]

/-- Workspace on the two grids. -/
abbrev Bed := W.prod (circle (N*m))

/-- Insert sensor workspace. -/
def frame : Port (W.prod (circle N)) (Bed W N m) :=
  (Port.refl W).prod (roundPort (dvd_mul_right _ _))

lemma frame_left :
    (Port.left W _).trans (frame W N m) = Port.left W _ :=
  Port.left_prod _ _

/-- Comparing register. -/
def pilot : Port (circle m) (Bed W N m) :=
  (roundPort (dvd_mul_left _ _)).trans (.right W _)

variable {V : Alphabet} {ℓ : ℕ} [NeZero ℓ]

/-- Circle motion. -/
def roll (c : V → ZMod ℓ) : Shift V (Bed W N m) :=
  fun v => steer fun _ => Equiv.addRight (tooth (N*m) (c v))

@[simp] lemma roll_apply (c : V → ZMod ℓ) (v : V) (a : Bed W N m) :
    roll W N m c v a = (a.1,a.2 + tooth (N*m) (c v)) := rfl

lemma pilot_roll (c : V → ZMod ℓ) (h : ℓ ∣ m) (v : V) (a) :
    (pilot W N m).get (roll W N m c v a) = (pilot W N m).get a + tooth m (c v) :=
  cell_move h (h.trans (dvd_mul_left _ _)) a.2 _

/-- Digit motion by addition. -/
def digit (c : V → ZMod ℓ) : Shift V (circle ℓ) :=
  fun v => Equiv.addRight (c v)

@[simp] lemma digit_apply (c : V → ZMod ℓ) (v : V) (a : ZMod ℓ) :
    digit c v a = a + c v := rfl

/-- Shear from digit to circle. -/
def clutch (ℓ : ℕ) [NeZero ℓ] : Perm ((circle ℓ).prod (Bed W N m)) :=
  steer (roll W N m (V := circle ℓ) (fun x => (x : ZMod ℓ)))

lemma clutch_shear (c : V → ZMod ℓ) (h : ℓ ∣ m) (v : V) (a) :
    clutch W N m ℓ (both (digit c) 1 v a) =
      both (digit c) (roll W N m c) v (clutch W N m ℓ a) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change a.2.2 + tooth (N*m) (a.1 + c v : ZMod ℓ) =
    a.2.2 + tooth (N*m) (a.1 : ZMod ℓ) + tooth (N*m) (c v)
  rw [add_assoc, tooth_add (h.trans (dvd_mul_left _ _))]

/-- Two W factors. -/
def doublePort : Port (W.prod W) ((Bed W N m).prod (Bed W N m)) :=
  (Port.left _ _).prod (.left _ _)

/-- Shear from one circle to another; along with an independent gate on both W. -/
def twin (e : Perm (W.prod W)) : Perm ((Bed W N m).prod (Bed W N m)) where
  toFun
    | ((a,x),(b,y)) => (((e (a,b)).1,x),((e (a,b)).2,(y : ZMod (N*m)) + x))
  invFun
    | ((a,x),(b,y)) => (((e.symm (a,b)).1,x),((e.symm (a,b)).2,(y : ZMod (N*m)) - x))
  left_inv := by rintro ⟨⟨_,_⟩,_,_⟩; simp
  right_inv := by rintro ⟨⟨_,_⟩,_,_⟩; simp

lemma twin_coasts (e : Perm (W.prod W)) :
    Coasts (doublePort W N m) e (twin W N m e) := fun _ _ => rfl

lemma twin_shear (e : Perm (W.prod W)) (c : V → ZMod ℓ) (v : V) (a) :
    twin W N m e (both (roll W N m c) 1 v a) =
      both (roll W N m c) (roll W N m c) v (twin W N m e a) :=
  Prod.ext rfl (Prod.ext rfl (add_assoc (a.2.2 : ZMod (N*m)) a.1.2 _).symm)

/-! ### Digit extraction -/

scoped instance (p : Nat.Primes) : NeZero p.val := ⟨p.prop.ne_zero⟩

variable {s : ℕ} (L : Fin s → Nat.Primes)

/-- Use the pilot reader to choose each shear. -/
def filterDigits : Sieve (Bed W N m) s where
  D i := circle (L i)
  read i := digit (fun a => radix (L i) ((pilot W N m).get a))

lemma filter_coherent : ∀ i a b, (pilot W N m).get a = (pilot W N m).get b →
    (filterDigits W N m L).read i a = (filterDigits W N m L).read i b := by
  intro i a b e
  dsimp only [filterDigits, digit]; rw [e]

lemma filter_sends (inj : Function.Injective L)
    (divides : ∀ i, (L i).val ∣ m)
    (i : Fin s) (cop : (m / (L i)).Coprime (L i)) (c : V → ZMod (L i)) :
    (filterDigits W N m L).Sends i (roll W N m c) (digit c) := by
  refine ⟨?_, ?_⟩
  · intro v a b
    change ZMod (L i) at b
    change (b : ZMod (L i)) + radix (L i) ((pilot W N m).get (roll W N m c v a)) =
      b + radix (L i) ((pilot W N m).get a) + c v
    rw [pilot_roll _ _ _ _ (divides i), radix_add (divides i),
      radix_tooth (divides i) cop, add_assoc]
  intro j lt v a
  have hp : (L j).val.Coprime (L i) :=
    (Nat.coprime_primes (L j).prop (L i).prop).mpr (fun h => lt.ne (inj (Subtype.ext h)))
  dsimp only [filterDigits, digit]
  rw [pilot_roll _ _ _ _ (divides i), radix_add (divides j),
    radix_other (divides j) (divides i) hp, add_zero]

/-! ### Energy of switching grids -/

open FinLaw

/-- Entropy cost of a nine-element list. -/
def nineCost : ℝ := Real.log (Nat.card (Set.Icc (-4 : ℤ) 4))

private lemma cond_grid {A : Alphabet}
    (p : Port (circle n) A) (q : Port (circle k) A)
    (compat : ∀ a, ∃ x, p.get a = cell n x ∧ q.get a = cell k x)
    (cmp : n ≤ 2 * k) :
    (unif A).condEntropy p.piece q.piece ≤ nineCost := by
  have code (a : A) : ∃ i : Set.Icc (-4 : ℤ) 4, (p.piece a : ZMod n) =
      cell n (toAddCircle (q.piece a)) + (i.val : ZMod n) := by
    obtain ⟨x,e,d⟩ := compat a
    obtain ⟨i,b,h⟩ := cell_list cmp x
    refine ⟨⟨i,abs_le.mp b⟩, ?_⟩
    rw [Port.piece_apply, Port.piece_apply, e, d]
    exact (sub_eq_iff_eq_add'.mp h)
  choose f h using code
  have r : (unif A).Refines (fun a => (f a,q.piece a)) p.piece := by
    intro a ha b hb e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    rw [h a,h b,u,v]
  have self : (unif A).condEntropy q.piece q.piece = 0 := by
    rw [condEntropy_eq_zero_iff]
    intro _ _ _ _; exact id
  refine (r.condEntropy_le q.piece).trans ?_
  rw [condEntropy_pair, self, add_zero]
  exact (condEntropy_le ..).trans ((unif A).entropy_le_log_card _)

lemma compare_grid [EN.ReadingComparisonResults] {S : Static} {C : Climate S}
    (h : C.Valid) {t : ℝ} (ht : 0 ≤ t)
    (nm : N ≤ 2*m) (mn : m ≤ 2*N) :
    dist (C.tag ((Port.right W _).trans (frame W N m)) t)
      (C.tag (pilot W N m) t) ≤ t * (2 * Real.sqrt nineCost) := by
  have := h.cone
  let p := (Port.right W _).trans (frame W N m)
  let q := pilot W N m
  have e := cond_grid p q (fun a => ⟨toAddCircle a.2, rfl, rfl⟩) nm
  have d := cond_grid q p (fun a => ⟨toAddCircle a.2, rfl, rfl⟩) mn
  have est := EN.dist_tag_le h.hasRate p.piece q.piece
  rw [one_mul,one_mul] at est
  have a (r) (v : Port r (Bed W N m)) :
      C.tag v t = dilate t (C.tag v 1) := by rw [Score2.dilate_eq, h.scale_tag v _ ht, mul_one]
  rw [a _ p, a _ q, dist_dilate _ _ ht, h.tag_eq, h.tag_eq, h.dist_embed]
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left
    (est.trans (add_le_add (Real.sqrt_le_sqrt e) (Real.sqrt_le_sqrt d))) ht

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
