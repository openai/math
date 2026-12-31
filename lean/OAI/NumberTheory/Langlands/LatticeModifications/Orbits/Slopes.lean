module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weighted.Monomial
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil

/-!
# Isocrystals and slopes

We present a factored isocrystal as a matrix `C` with Frobenius given by `C F`.
Our slopes are per *single* step, indexed on all factors; the manuscript
also uses slopes per circuit, namely `f` times ours where `f` is the length
of the cycle of factors. We allow monomial bases not necessarily reduced;
we'll prove agreement with the (also formalized) reduced circuit description.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]

abbrev Model (n : ℕ) (E : Type) := E → Weighted (Fin n)
abbrev Slopes (n : ℕ) (E : Type) := E → Fin n → ℚ

variable (σ : Equiv.Perm E)

/-- Total weighted permutation including movement of factors. -/
def total (M : Model n E) : Weighted (E × Fin n) where
  perm :=
    { toFun := fun (e,i) => (σ.symm e, (M e).perm i)
      invFun := fun (e,i) => (σ e, (M (σ e)).perm.symm i)
      left_inv := by intro; simp
      right_inv := by intro; simp }
  weight := fun (e,i) => (M e).weight i

@[simp] lemma total_perm (M : Model n E) (e : E) (i : Fin n) :
    (total σ M).perm (e,i) = (σ.symm e, (M e).perm i) := rfl

@[simp] lemma total_weight (M : Model n E) (e : E) (i : Fin n) :
    (total σ M).weight (e,i) = (M e).weight i := rfl

/-- Slopes of a monomial model. -/
def slopes (M : Model n E) : Slopes n E :=
  fun e i => (total σ M).slope (e,i)

variable (p R) in
def eval (M : Model n E) : Gauge n E (Laurent p R) :=
  fun e => (M e).monomialUnit (Laurent.pu p R)

@[simp] lemma eval_one : eval p R (1 : Model n E) = 1 :=
  funext fun _ => Units.ext (Weighted.one_monomial _)

@[simp] lemma eval_matrix (M : Model n E) (e : E) :
    Gauge.matrix (eval p R M) e = (M e).matrix p R := rfl

/-- Equality up to permutation. -/
def Match {I α : Type*} (a b : I → α) : Prop :=
  ∃ π : Equiv.Perm I, ∀ i, a i = b (π i)

namespace Match
variable {I α : Type*} {a b c : I → α}

lemma of_eq (h : a = b) : Match a b :=
  ⟨1, congrFun h⟩

@[refl] lemma refl (a : I → α) : Match a a := of_eq rfl

@[symm] lemma symm (h : Match a b) : Match b a := by
  obtain ⟨π,h⟩ := h
  exact ⟨π.symm, fun i => by rw [h, Equiv.apply_symm_apply]⟩

lemma trans (h : Match a b) (g : Match b c) : Match a c := by
  obtain ⟨π,h⟩ := h
  obtain ⟨τ,g⟩ := g
  exact ⟨π.trans τ, fun i => (h i).trans (g _)⟩

instance : Trans (@Match I α) Match Match := ⟨trans⟩

@[simp] lemma right_zero [Zero α] : Match a 0 ↔ a = 0 :=
  ⟨fun ⟨_,h⟩ => funext h, of_eq⟩

end Match

/-- Neutral slopes. -/
def Balanced (q : Slopes n E) : Prop := ∀ e, ∑ i, q e i = 0

/-- Manuscript orbit gap, summing over all ordered pairs but counting only
positive differences (no sorting necessary). -/
def gap [Fintype E] (q : Slopes n E) : ℚ :=
  ∑ e, ∑ i, ∑ j, max (q e i - q e j) 0

abbrev period (e : E) := Function.minimalPeriod σ e

abbrev OneGL (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (n : ℕ) :=
  (Matrix (Fin n) (Fin n) (Laurent p R))ˣ

variable [ZeroCast R p] [PerfectRing R p]

/-- Frobenius on a matrix in one factor. -/
def frob : OneGL p R n →* OneGL p R n :=
  Units.map Laurent.frob.toRingHom.mapMatrix.toMonoidHom

lemma F_apply (H : Gauge n E (Laurent p R)) (e : E) :
    Gauge.F σ H e = frob (H (σ.symm e)) := rfl

variable (C : Gauge n E (Laurent p R))

/-- A basis normalizes the isocrystal to a specified monomial form. -/
def Normal (H : Gauge n E (Laurent p R)) (M : Model n E) : Prop :=
  C * Gauge.F σ H = H * eval p R M

/-- Slopes (arbitrarily ordered). -/
def HasSlopes (q : Slopes n E) : Prop :=
  ∃ H M, Normal σ C H M ∧ ∀ e, Match (q e) (slopes σ M e)

lemma Normal.hasSlopes {σ : Equiv.Perm E} {C H : Gauge n E (Laurent p R)}
    {M : Model n E} (h : Normal σ C H M) : HasSlopes σ C (slopes σ M) :=
  ⟨_, _, h, fun _ => .refl _⟩

/-- Basicity (all slopes zero). -/
abbrev Basic : Prop := HasSlopes σ C 0

/-- Iterate on a basis starting at factor e. -/
def walk (e : E) : ℕ → OneGL p R n → OneGL p R n
  | 0, H => H
  | i+1, H => C ((σ^(i+1)) e) * frob (walk e i H)

/-- A basis normalizes one circuit. -/
def Circuit (e : E) (H : OneGL p R n) (P : Weighted (Fin n)) : Prop :=
  walk σ C e (period σ e) H = H * P.monomialUnit (Laurent.pu p R)

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

/-! # Matrix Hom of isocrystals -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]

abbrev Entries (n : ℕ) (E : Type) := E × Fin n × Fin n

/-- Matrix family seen as tuple. -/
def entries {S : Type} [AddCommGroup S] : MatFamily n E S ≃+ (Entries n E → S) where
  toFun X := fun a => X a.1 a.2.1 a.2.2
  invFun x := fun e => Matrix.of fun i j => x (e,i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (σ : Equiv.Perm E) (M N : Model n E)

/-- Weighted permutation on matrix entries of the Hom. -/
def hom : Weighted (Entries n E) where
  perm :=
    { toFun := fun (e,i,j) => (σ.symm e, (M e).perm i, (N e).perm j)
      invFun := fun (e,i,j) => (σ e, (M (σ e)).perm.symm i, (N (σ e)).perm.symm j)
      left_inv := by intro; simp
      right_inv := by intro; simp }
  weight := fun (e,i,j) => (M e).weight i - (N e).weight j

variable [ZeroCast R p] [PerfectRing R p]
variable (C D : Gauge n E (Laurent p R))

/-- Frobenius on Hom(D,C). -/
def T : MatFamily n E (Laurent p R) →+ MatFamily n E (Laurent p R) where
  toFun X := Gauge.matrix C * MatFamily.F σ X * Gauge.matrix D⁻¹
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, mul_add, add_mul]

lemma T_matrix (H : Gauge n E (Laurent p R)) :
    T σ C D (Gauge.matrix H) = Gauge.matrix (C * Gauge.F σ H * D⁻¹) := rfl

lemma T_mul (S : Gauge n E (Laurent p R)) (X Y : MatFamily n E (Laurent p R)) :
    T σ C D X * T σ D S Y = T σ C S (X * Y) := by
  simp only [T, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, mul_assoc]
  rw [← mul_assoc (Gauge.matrix D⁻¹), Gauge.matrix_inv_mul_matrix, one_mul]

lemma T_mul_D (X : MatFamily n E (Laurent p R)) :
    T σ C D X * Gauge.matrix D = Gauge.matrix C * MatFamily.F σ X := by
  change _ * Gauge.matrix D⁻¹ * _ = _
  rw [mul_assoc, Gauge.matrix_inv_mul_matrix, mul_one]

lemma T_eval (X : MatFamily n E (Laurent p R)) (a : Entries n E) :
    entries (T σ (eval p R M) (eval p R N) X) a =
      ↑(Laurent.pu p R ^ (hom σ M N).weight a) *
      Laurent.frob (entries X ((hom σ M N).perm a)) := by
  obtain ⟨e,i,j⟩ := a
  have h := congrArg (fun Y => Y e i ((N e).perm j))
    (T_mul_D σ (eval p R M) (eval p R N) X)
  simp only [Pi.mul_apply, eval_matrix, Weighted.matrix, Weighted.mul_monomial_apply_perm,
    Weighted.monomial_mul_apply, MatFamily.F_entry] at h
  apply ((Laurent.pu p R ^ (N e).weight j).isUnit.mul_left_inj).mp
  refine h.trans ?_
  rw [mul_right_comm (↑(Laurent.pu p R ^ (hom σ M N).weight (e,i,j)) : Laurent p R),
    ← Units.val_mul, ← zpow_add]
  simp only [hom, sub_add_cancel]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
