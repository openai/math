module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Arithmetic

/-! # Base-change lemmas for slopes -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {σ : Equiv.Perm E} {q q' : Slopes n E}

lemma Balanced.rank (h : Balanced q) (hq : q ≠ 0) : 2 ≤ n := by
  cases n with
  | zero => exact (hq (funext fun _ => funext fun i => Fin.elim0 i)).elim
  | succ n =>
    cases n with
    | zero => exact (hq (funext fun e => funext fun i => by
        rw [show i = 0 by omega]; simpa using h e)).elim
    | succ => omega

lemma gap_nonneg [Fintype E] (q : Slopes n E) : 0 ≤ gap q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => le_max_right _ _

@[simp] lemma slopes_one : slopes σ (1 : Model n E) = 0 := by
  funext e i
  simp [slopes, Weighted.slope, Weighted.cost, total]

section
variable {R S : Type} [CommRing R] [CommRing S]
  [ZeroCast R p] [ZeroCast S p] [PerfectRing R p] [PerfectRing S p]
  {C D H : Gauge n E (Laurent p R)}

lemma basic_of_trivialize (h : C * F σ H = H) : Basic σ C :=
  ⟨H, 1, by rw [Normal, eval_one, mul_one, h], by simp only [slopes_one]; exact fun _ => .refl _⟩

lemma HasSlopes.congr (h : HasSlopes σ C q)
    (eq : ∀ e, Match (q e) (q' e)) : HasSlopes σ C q' := by
  obtain ⟨H,M,n,m⟩ := h
  exact ⟨H,M,n,fun e => (eq e).symm.trans (m e)⟩

lemma HasSlopes.conjugate (h : HasSlopes σ C q) (e : D * F σ H = H * C) :
    HasSlopes σ D q := by
  obtain ⟨J,M,n,m⟩ := h
  exact ⟨H*J, M, by rw [Normal, map_mul, ← mul_assoc, e, mul_assoc, n, mul_assoc], m⟩

lemma HasSlopes.map (h : HasSlopes σ C q) (f : R →+* S) :
    HasSlopes σ (map (Laurent.map f) C) q := by
  obtain ⟨H,M,n,m⟩ := h
  refine ⟨Gauge.map (Laurent.map f) H, M, ?_, m⟩
  rw [Normal, F_map, ← map_mul, n, map_mul]
  exact congrArg _ (funext fun e => Units.ext (Weighted.map_matrix (M e) p (Laurent.map f)))

lemma map_iter (C : Gauge n E (Laurent p R)) (f : R →+* S) (t : ℕ) :
    map (Laurent.map f) (iter σ C t) = iter σ (map (Laurent.map f) C) t := by
  induction t with
  | zero => simp [iter]
  | succ t ih => rw [iter, map_mul, ← F_map, ih, iter]
end

variable [Fintype E] {K K' : Type} [Field K] [Field K']
  [CharP K p] [CharP K' p] [IsAlgClosed K] [IsAlgClosed K']
  {C : Gauge n E (Laurent p K)}

lemma Arithmetic.map_iff (h : Arithmetic p n σ) (f : K →+* K') :
    HasSlopes σ (map (Laurent.map f) C) q ↔ HasSlopes σ C q := by
  refine ⟨fun H => ?_, fun H => H.map f⟩
  obtain ⟨q', hq⟩ := (h.classification C).exists_slopes
  exact hq.congr ((h.classification _).unique (hq.map f) H)

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
variable {R S : Type} [CommRing R] [CommRing S]
  [ZeroCast R p] [ZeroCast S p] [PerfectRing R p] [PerfectRing S p]

/-- Equations detecting the filtration condition under any base change. -/
def MatFamily.equations (x : MatFamily n E (Laurent p R)) (a : ℤ) : Set R :=
  {r | ∃ e i j m, m < a ∧ (x e i j).digit m = r}

lemma MatFamily.fil_map_iff (x : MatFamily n E (Laurent p R)) (a : ℤ)
    (f : R →+* S) :
    (map (Laurent.map f) x).Fil a ↔ x.equations a ⊆ (RingHom.ker f : Set R) := by
  constructor
  · rintro h _ ⟨e,i,j,m,hm,rfl⟩
    change f _ = 0
    rw [← Laurent.digit_map]
    exact h e i j m hm
  · intro h e i j m hm
    change (Laurent.map f (x e i j)).digit m = 0
    rw [Laurent.digit_map]
    exact h ⟨e,i,j,m,hm,rfl⟩

def Gauge.equations (g : Gauge n E (Laurent p R)) (a : ℤ) : Set R :=
  (matrix g).equations (-a) ∪ (matrix g⁻¹).equations (-a)

lemma Gauge.bounded_map_iff (g : Gauge n E (Laurent p R)) (a : ℤ)
    (f : R →+* S) :
    (map (Laurent.map f) g).Bounded a ↔ g.equations a ⊆ (RingHom.ker f : Set R) := by
  rw [Bounded, ← map_inv]
  simp only [matrix_map, MatFamily.fil_map_iff, equations, Set.union_subset_iff]

end OAI.NumberTheory.Langlands.LatticeModifications
