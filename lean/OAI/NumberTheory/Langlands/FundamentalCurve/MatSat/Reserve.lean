module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatSat.Test
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Closed
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-!
# Reserving a matrix reading for every potential test
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatSat

open Shadow Shadow.Stage


section reader

variable {k R A : Type*} [CommRing k] [CommRing R] [Ring A] {n : ℕ}
variable (f : R →+* A) (u : Mat n k →+* A)

/-- Matrix reading using entries and matrix units in the same ring. -/
def scan (X : Mat n R) : A :=
  ∑ i, ∑ j, f (X i j) * u (.single i j 1)

theorem scan_mem {X : Mat n R} {S : Subring A} (h : ∀ i j, f (X i j) ∈ S)
    (hu : ∀ z, u z ∈ S) : scan f u X ∈ S :=
  S.sum_mem fun i _ => S.sum_mem fun j _ => S.mul_mem (h i j) (hu _)

theorem scan_commute {X : Mat n R} {a : A} (h : ∀ i j, Commute a (f (X i j)))
    (hu : ∀ z, Commute a (u z)) : Commute a (scan f u X) :=
  Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    (h i j).mul_right (hu _)

theorem scan_scalar (r : R) : scan f u (algebraMap R _ r) = f r := by
  simp [scan, Matrix.algebraMap_matrix_apply, apply_ite f, ite_mul]
  rw [← Finset.mul_sum, ← map_sum, Matrix.sum_single_one, map_one, mul_one]

theorem scan_mul (c : ∀ z r, Commute (u z) (f r)) (X Y : Mat n R) :
    scan f u (X * Y) = scan f u X * scan f u Y := by
  unfold scan
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, mul_assoc, (c _ _).left_comm, ← map_mul u]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (f := fun l => ∑ q, f (X i j) *
    (f (Y l q) * u (Matrix.single i j 1 * Matrix.single l q 1)))]
  · simp [Matrix.single_mul_single_same]
  · intro l _ h
    simp [Matrix.single_mul_single_of_ne _ _ _ _ h.symm]

def scanHom (c : ∀ z r, Commute (u z) (f r)) : Mat n R →+* A where
  toFun := scan f u
  map_zero' := by simpa using scan_scalar f u 0
  map_one' := by simpa using scan_scalar f u 1
  map_add' X Y := by simp [scan, add_mul, Finset.sum_add_distrib]
  map_mul' := scan_mul f u c

theorem scan_solves (c : ∀ z r, Commute (u z) (f r)) {t : Slot n → R} (ht : Valid t) :
    solves (f ∘ t) (scan f u ∘ mats t) := by
  have h := ht.solves.map (scanHom f u c)
  rwa [show (f ∘ t) = scanHom f u c ∘ (algebraMap R _ ∘ t) from
    funext fun _ => (scan_scalar f u _).symm]

end reader

universe u

variable {k W M : Type u} [CommRing k] {P : Pool W} {m : M → Model k P} (B : Stage m)

/-- A potential matrix closure test in any column. -/
structure Key where
  j : ℕ
  n : ℕ
  t : Slot n → B.env

/-- Reservation: a row within the specified column, and matrix units there. -/
structure Reserve where
  base : B.Rows
  col : ℕ → B.Rows
  disjoint : Pairwise (fun i j => Disjoint (Set.range (col i)) (Set.range (col j)))
  row : Key B → P.I
  inj : Function.Injective row
  fresh q : row q ∉ Set.range base
  mem q : row q ∈ Set.range (col q.j)
  unit (q : Key B) : Mat q.n k →+* Families m
  support (q) (z) : unit q z ∈ B.envOn {row q}

variable {B}

open Cardinal

theorem key_size (room : B.MatrixRoom) : #(Key B) ≤ P.κ := by
  let f (w : Σ p : ℕ × ℕ, Slot p.2 → B.env) : Key B := ⟨w.1.1,w.1.2,w.2⟩
  have hf : Function.Surjective f := fun q => ⟨⟨⟨q.j,q.n⟩, q.t⟩, rfl⟩
  apply (mk_le_of_surjective hf).trans
  rw [mk_sigma]
  have ht (p : ℕ × ℕ) : #(Slot p.2 → B.env) ≤ P.κ := by
    rw [mk_arrow, mk_fintype (Slot _), lift_natCast, power_natCast, lift_uzero]
    exact (pow_le_pow_left' room.small _).trans (power_nat_le P.aleph0_le)
  apply (sum_le_sum _ _ ht).trans
  rw [sum_const, lift_uzero]
  exact mul_le_of_le P.aleph0_le (by simpa [mk_prod] using P.aleph0_le) le_rfl

theorem Reserve.nonempty (room : B.MatrixRoom) : Nonempty (Reserve B) := by
  obtain ⟨p, hp⟩ := B.nat_columns
  choose c hc using room.place
  obtain ⟨s⟩ := Place.nonempty_of_large (fun q : Key B => c q.n) B.color
    (fun _ => (key_size room).trans (B.full _).ge)
  let r (q : Key B) := p (q.j+1) (s q)
  have hr q : B.color (r q) = c q.n := ((p _).label _).trans (s.label q)
  let u (q : Key B) := (hc _ _ (hr q)).some
  exact ⟨{
    base := p 0
    col j := p (j+1)
    disjoint := by
      intro i j h
      rw [Set.disjoint_left]
      rintro _ ⟨x,rfl⟩ ⟨y,e⟩
      exact hp (by omega) x y e.symm
    row := r
    inj := by
      intro q q' e
      have e' : q.j+1 = q'.j+1 := by by_contra! h; exact hp h _ _ e
      unfold r at e
      rw [e'] at e
      exact s.injective ((p _).injective e)
    fresh q := by
      rintro ⟨x, e⟩
      exact hp (j := 0) (k := q.j+1) (by omega) _ _ e
    mem q := ⟨_,rfl⟩
    unit q := ((B.envWord {r q}).val.comp (u q)).toRingHom
    support q z := ⟨{r q}, by simp, (u q z).property⟩
  }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatSat
