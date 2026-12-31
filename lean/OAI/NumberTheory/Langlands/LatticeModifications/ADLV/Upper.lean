module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Upper triangular frames
-/

@[expose] public section

noncomputable section

/-! ## Trimming upper triangular matrices along a cut -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def Upper (g : GroupMat n p R) : Prop := g.val.BlockTriangular id

namespace Upper

variable {g h : GroupMat n p R}

lemma below (u : Upper g) {i j} (lt : j < i) : g.val i j = 0 := u lt

lemma mul (u : Upper g) (v : Upper h) : Upper (g * h) :=
  Matrix.BlockTriangular.mul u v

lemma inv (u : Upper g) : Upper g⁻¹ := by
  let := g.invertible
  have e : g.val⁻¹ = (g⁻¹).val := Matrix.inv_eq_left_inv g.inv_val
  unfold Upper
  exact e ▸ Matrix.blockTriangular_inv_of_blockTriangular u

lemma map (u : Upper g) (f : Laurent p R →+* Laurent p S) : Upper (gmap f g) :=
  Matrix.BlockTriangular.map f u

lemma det (u : Upper g) : g.val.det = ∏ i, g.val i i :=
  Matrix.det_of_isUpperTriangular u

end Upper

/-- Strict upper-right rectangle. -/
def cross (k : ℕ) (i j : Fin n) := i.val < k ∧ k ≤ j.val

instance (k : ℕ) (i j : Fin n) : Decidable (cross k i j) := inferInstanceAs (Decidable (_ ∧ _))

def slit (k : ℕ) (A : Mat n p R) : Mat n p R :=
  Matrix.of fun i j => if cross k i j then 0 else A i j

lemma slit_apply (k) (A : Mat n p R) (i j) :
    slit k A i j = if cross k i j then 0 else A i j := rfl

lemma slit_one (k) : slit k (1 : Mat n p R) = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    rw [slit_apply, ite_eq_right]
    unfold cross; omega
  · simp [slit_apply, e]

namespace Upper

variable {g h : GroupMat n p R}

lemma slit_mul (u : Upper g) (v : Upper h) (k) :
    slit k (g.val * h.val) = slit k g.val * slit k h.val := by
  ext i j
  rw [slit_apply, Matrix.mul_apply, Matrix.mul_apply]
  split
  · rename_i ij
    refine Eq.symm <| Finset.sum_eq_zero fun a _ => ?_
    rw [slit_apply, slit_apply]
    have : cross k i a ∨ cross k a j := by unfold cross at *; omega
    rcases this with e|e <;> simp [e]
  · rename_i ij
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [slit_apply, slit_apply]
    by_cases ia : cross k i a
    · have : j < a := by unfold cross at *; omega
      simp [ia, v.below this]
    by_cases aj : cross k a j
    · have : a < i := by unfold cross at *; omega
      simp [aj, u.below this]
    rw [ite_eq_right ia, ite_eq_right aj]

def trim (u : Upper g) (k : ℕ) : GroupMat n p R where
  val := slit k g.val
  inv := slit k (g⁻¹).val
  val_inv := by rw [← u.slit_mul u.inv]; simpa using slit_one (n:=n) (p:=p) (R:=R) k
  inv_val := by rw [← u.inv.slit_mul u]; simpa using slit_one (n:=n) (p:=p) (R:=R) k

lemma trim_val (u : Upper g) (k) : (u.trim k).val = slit k g.val := rfl

lemma trim_diag (u : Upper g) (k i) : (u.trim k).val i i = g.val i i := by
  rw [trim_val, slit_apply, ite_eq_right]
  unfold cross
  omega

lemma trim_upper (u : Upper g) (k) : Upper (u.trim k) := by
  intro i j lt
  change j < i at lt
  simp [trim_val, slit_apply, u.below lt]

lemma trim_det (u : Upper g) (k) : (u.trim k).val.det = g.val.det := by
  rw [(u.trim_upper k).det, u.det]
  simp only [trim_diag]

lemma map_trim (u : Upper g) (f : Laurent p R →+* Laurent p S) (k) :
    gmap f (u.trim k) = (u.map f).trim k := by
  apply Units.ext
  ext i j
  by_cases cross k i j <;> simp [gmap_apply, trim_val, slit_apply, *]

end Upper

variable [PerfectRing R p] [ZeroCast R p]

lemma Size.slit {m : ℤ} {A : Mat n p R} (s : Size m A) (k) : Size m (slit k A) := by
  intro i j
  rw [slit_apply]
  split
  · exact Laurent.zero_fil _
  · exact s i j

lemma degree_trim {g : GroupMat n p R} (u : Upper g) (k) :
    degree (u.trim k) = degree g := by simp [degree, u.trim_det]

lemma Bound.trim {g : GroupMat n p R} (u : Upper g) {m} (b : Bound m g) (k) :
    Bound m (u.trim k) := ⟨b.1.slit _, b.2.slit _⟩

lemma Step.trim {g h : GroupMat n p R} {w : ℤ} (s : Step w g h)
    (u : Upper g) (v : Upper h) (k) :
    Step w (u.trim k) (v.trim k) where
  forward hw := by
    have t := (s.forward hw).slit k
    rw [Units.val_mul, u.inv.slit_mul v] at t
    exact t
  backward hw := by
    have t := (s.backward hw).slit k
    rw [Units.val_mul, v.inv.slit_mul u] at t
    exact t
  degree_diff := by rw [degree_trim, degree_trim, s.degree_diff]

lemma Good.trim {V : Type} {D : Diagram V} {m : ℤ} {x : Frames n p V R}
    (g : Good D m x) (u : ∀ v, Upper (x v)) (k : ℕ) :
    Good D m (fun v => (u v).trim k) where
  bound v := (g.bound v).trim _ _
  step v := by
    rw [Upper.map_trim]
    exact (g.step v).trim _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV

/-! ## Right triangularization -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

namespace Eliminate

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {k : Type} [Field k] [PerfectRing k p] [ZeroCast k p]

lemma ratio {x y : Laurent p k} (h : x.ord ≤ y.ord) :
    ∃ z : Laurent p k, z.Fil 0 ∧ y + z * x = 0 := by
  by_cases e : x = 0
  · simp [e] at h
    exact ⟨0, Laurent.zero_fil _, by simp [h]⟩
  obtain ⟨v, hv⟩ := Laurent.exists_ord_eq e
  rw [hv] at h
  have hi : (x⁻¹).Fil (-v) := by rw [← Laurent.le_ord_iff, Laurent.ord_inv_of_ord hv]
  exact ⟨-y * x⁻¹, by simpa using (Laurent.le_ord_iff.mp h).neg.mul hi, by simp [e]⟩

/-- A localized elimination operation. -/
structure Move (i j : Fin n) (g h : GroupMat n p k) : Prop where
  bound : Bound 0 (g⁻¹ * h)
  fixed (a b) : b ≠ i → b ≠ j → h.val a b = g.val a b
  pair (a) : g.val a i = 0 → g.val a j = 0 → h.val a i = 0 ∧ h.val a j = 0

lemma pass {g h z : GroupMat n p k} (u : Bound 0 (g⁻¹ * h)) (v : Bound 0 (h⁻¹ * z)) :
    Bound 0 (g⁻¹ * z) := by simpa [mul_assoc] using u.mul v

variable {i j : Fin n}

lemma Move.trans {g h z : GroupMat n p k} (u : Move i j g h) (v : Move i j h z) :
    Move i j g z where
  bound := pass u.bound v.bound
  fixed a b e f := by rw [v.fixed a b e f, u.fixed a b e f]
  pair a e f := (u.pair a e f).elim (v.pair a)

lemma clear_le (ne : i ≠ j) (g : GroupMat n p k)
    (le : (g.val i i).ord ≤ (g.val i j).ord) :
    ∃ h, Move i j g h ∧ h.val i j = 0 := by
  obtain ⟨z, hz, e⟩ := ratio le
  refine ⟨g * shear ne z, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using bound_shear ne hz
  · intro a b _ f; simp [shear_val, f]
  · intro a hi hj; simp [shear_val, ne, hi, hj]
  · rw [Units.val_mul, shear_val, Matrix.mul_transvection_apply_same, e]

lemma clear (ne : i ≠ j) (g : GroupMat n p k) :
    ∃ h, Move i j g h ∧ h.val i j = 0 := by
  rcases le_total (g.val i i).ord (g.val i j).ord with le|le
  · exact clear_le ne g le
  have m : Move i j g (g * spin ne 1) := by
    constructor
    · simpa using bound_spin ne (Laurent.one_fil (p := p) (R := k))
    · intro a b e f; simp [spin_columns, e, f]
    · intro a hi hj; simp [spin_columns, ne.symm, hi, hj]
  obtain ⟨h, n, e⟩ := clear_le ne (g * spin ne 1) (by simpa [spin_columns, ne.symm])
  exact ⟨h, m.trans n, e⟩

def Clean (r : ℕ) (g : GroupMat n p k) : Prop :=
  ∀ a b, r ≤ a.val → b < a → g.val a b = 0

lemma Move.clean (ji : j < i) {g h : GroupMat n p k} (m : Move i j g h)
    (s : Clean (i.val+1) g) : Clean (i.val+1) h := by
  intro a b e f
  have ia : i < a := by omega
  have p := m.pair a (s _ _ e ia) (s _ _ e (ji.trans ia))
  by_cases bi : b = i
  · rw [bi, p.1]
  by_cases bj : b = j
  · rw [bj, p.2]
  rw [m.fixed _ _ bi bj, s _ _ e f]

lemma row (i : Fin n) (g : GroupMat n p k) (s : Clean (i.val+1) g) :
    ∃ h, Bound 0 (g⁻¹ * h) ∧ Clean i.val h := by
  have aux (r : ℕ) (ri : r ≤ i.val) :
      ∃ h, Bound 0 (g⁻¹ * h) ∧ Clean (i.val+1) h ∧
        ∀ b : Fin n, b.val < r → h.val i b = 0 := by
    induction r with
    | zero => exact ⟨g, by simpa using Bound.one, s, by simp⟩
    | succ r ih =>
      obtain ⟨h, b, t, c⟩ := ih (by omega)
      let j : Fin n := ⟨r, by omega⟩
      have ji : j < i := ri
      obtain ⟨z, m, e⟩ := clear ji.ne' h
      refine ⟨z, pass b m.bound, m.clean ji t, fun a ha => ?_⟩
      by_cases aj : a = j
      · rw [aj, e]
      have ai : a < i := by omega
      rw [m.fixed _ _ ai.ne aj, c a (by have : j.val = r := rfl; omega)]

  obtain ⟨h, b, t, c⟩ := aux i.val le_rfl
  refine ⟨h, b, fun a x e f => ?_⟩
  by_cases ai : a = i
  · subst a; exact c _ f
  · exact t _ _ (by omega) f

lemma triangular (g : GroupMat n p k) :
    ∃ h, Bound 0 (g⁻¹ * h) ∧ Upper h := by
  have aux (r) (rn : r ≤ n) : ∃ h, Bound 0 (g⁻¹ * h) ∧ Clean r h := by
    induction rn using Nat.decreasingInduction with
    | self =>
      exact ⟨g, by simpa using Bound.one, fun a _ e => (a.isLt.not_ge e).elim⟩
    | @of_succ r hr ih =>
      obtain ⟨h, b, c⟩ := ih
      obtain ⟨z, u, v⟩ := row ⟨r, hr⟩ h c
      exact ⟨z, pass b u, v⟩
  obtain ⟨h, b, c⟩ := aux 0 (Nat.zero_le _)
  exact ⟨h, b, fun _ _ lt => c _ _ (Nat.zero_le _) lt⟩

end Eliminate
end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
