module

public import OAI.NumberTheory.Langlands.LatticeModifications.ToriString
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Congr

/-!
# Three bands

For the dominant block, the pointwise shifts of frame giving a
straight path lie in a nilradical with three bands; commutators
are central.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Escape

structure Bands (n : ℕ) where
  wt : Fin n → ℤ
  short : ∀ i j, wt i ≤ wt j + 2

namespace Bands

open Tori Gauge

variable {n : ℕ} (b : Bands n)

abbrev Root := {p : Fin n × Fin n // b.wt p.2 < b.wt p.1}

variable {b}

namespace Root
variable (p : b.Root)

abbrev i := p.val.1
abbrev j := p.val.2

lemma ne : p.i ≠ p.j := fun e => p.prop.ne (congrArg _ e.symm)
lemma ext {p q : b.Root} (h : p.i = q.i) (h' : p.j = q.j) : p = q :=
  Subtype.ext (Prod.ext h h')

end Root

abbrev Strip (b : Bands n) (E R : Type) := b.Root → E → R

namespace Strip

variable {E D R S : Type}

def shift (σ : E ≃ D) (f : R → S) (x : b.Strip E R) : b.Strip D S :=
  fun p d => f (x p (σ.symm d))

abbrev along (f : R → S) (x : b.Strip E R) : b.Strip E S :=
  shift (.refl _) f x

def read (b : Bands n) (x : MatFamily n E R) : b.Strip E R :=
  fun p e => x e p.i p.j

variable [CommRing R] [CommRing S] (x y : b.Strip E R)

def m : b.Strip E R →+ MatFamily n E R where
  toFun t e := Matrix.of fun i j =>
    if h : b.wt j < b.wt i then t ⟨(i,j), h⟩ e else 0
  map_add' _ _ := by ext e i j; simp; split <;> simp
  map_zero' := by ext; simp

lemma m_apply (e i j) :
    m x e i j = if h : b.wt j < b.wt i then x ⟨(i,j),h⟩ e else 0 := rfl

lemma m_root (e) (p : b.Root) : m x e p.i p.j = x p e := dite_eq_left p.prop

lemma m_shift (σ : E ≃ D) (f : R →+* S) :
    MatFamily.shiftMap σ f (m x) = m (x.shift σ f) := by
  ext; simp [MatFamily.shiftMap_apply,m_apply,shift,apply_dite f]

lemma m_read (M : MatFamily n E R) (h : ∀ e i j, b.wt i ≤ b.wt j → M e i j = 0) :
    m (read b M) = M := by
  ext; rw [m_apply]
  split
  · rfl
  · exact (h _ _ _ (by omega)).symm

lemma read_m : read b (m x) = x := funext fun p => funext fun _ => m_root _ _ p

lemma band_zero (e i j) (h : b.wt i < b.wt j + 2) :
    (m x * m y) e i j = 0 := by
  rw [Pi.mul_apply, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun _ _ => by
    rw [m_apply, m_apply]; split_ifs <;> first | simp | omega

lemma triple (z : b.Strip E R) : m x * m y * m z = 0 := by
  ext e i j; rw [Pi.mul_apply,Matrix.mul_apply]
  exact Finset.sum_eq_zero fun _ _ => by
    rw [m_apply]; split
    · rw [band_zero _ _ _ _ _ (by have := b.short i j; omega), zero_mul]
    · rw [mul_zero]

def cross := read b (m x * m y)

lemma m_cross : m (x.cross y) = m x * m y :=
  m_read _ fun _ _ _ _ => band_zero _ _ _ _ _ (by omega)

def combine := x + y + x.cross y

def negated := -x + x.cross x

/-- Unipotent change of frame. -/
def u : Gauge n E R :=
  ofMatrix (1 + m x) (1 + (-m x + m x * m x))
    (by simp only [mul_add,add_mul,mul_neg,mul_one,one_mul,← mul_assoc,triple]; abel)
    (by simp only [mul_add,add_mul,neg_mul,mul_one,one_mul,triple]; abel)

lemma matrix_u : matrix x.u = 1 + m x := rfl

lemma matrix_u_inv :
    matrix x.u⁻¹ = 1 + (-m x + m x * m x) := rfl

lemma read_u : read b (matrix x.u) = x := by
  ext p e; simp [read,matrix_u,m_root,p.ne]

lemma u_injective : Function.Injective (u : b.Strip E R → _) :=
  Function.LeftInverse.injective (g := fun x => read b (matrix x)) read_u

@[simp] lemma u_zero : (0 : b.Strip E R).u = 1 := by
  apply matrix_injective; simp [matrix_u]

lemma u_combine : (x.combine y).u = x.u * y.u := by
  apply matrix_injective
  rw [matrix_u,map_mul,matrix_u,matrix_u]
  simp only [combine,map_add,m_cross,add_mul,mul_add,one_mul,mul_one]
  abel

lemma u_negated : x.negated.u = x.u⁻¹ := by
  apply matrix_injective
  rw [matrix_u,matrix_u_inv,negated,map_add,map_neg,m_cross]

lemma u_shift (σ : E ≃ D) (f : R →+* S) :
    shiftMap σ f x.u = (x.shift σ f).u := by
  apply matrix_injective
  rw [matrix_shiftMap,matrix_u,matrix_u,map_add,map_one,m_shift]

lemma u_along (f : R →+* S) : map f x.u = (x.along f).u := u_shift ..

lemma congr_u (I : Ideal R) :
    Congr I x.u y.u ↔ ∀ p e, x p e - y p e ∈ I := by
  rw [Congr,u_along,u_along,u_injective.eq_iff,funext_iff]
  exact forall_congr' fun _ => funext_iff.trans (forall_congr' fun _ => Ideal.Quotient.eq)

lemma dg_mul_u (d : DVec n E Rˣ)
    (h : ∀ (p : b.Root) e, (d e p.i).val * x p e = y p e * (d e p.j).val) :
    dg d * x.u = y.u * dg d := by
  apply matrix_injective
  rw [map_mul,map_mul,matrix_u,matrix_u,mul_add,add_mul,mul_one,one_mul]
  congr 1
  ext e i j
  rw [Pi.mul_apply,Pi.mul_apply,matrix_apply,dg_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal,m_apply,m_apply]
  split
  · rename_i k; exact h ⟨(i,j),k⟩ e
  · simp

/-- A ratio in a coefficient extension. -/
lemma dg_mul_u_map (d : DVec n E Sˣ) (f : R →+* S)
    (h : ∀ (p : b.Root) e, f (y p e) = (d e p.i / d e p.j).val * f (x p e)) :
    dg d * map f x.u = map f y.u * dg d := by
  rw [u_along,u_along]
  apply dg_mul_u
  intro p e
  change _ * f (x p e) = f (y p e) * _
  rw [h,mul_right_comm,← Units.val_mul,div_mul_cancel]

def single (p : b.Root) (z : E → R) : b.Strip E R :=
  fun q => if p = q then z else 0

lemma m_single (p : b.Root) (z : E → R) (e i j) :
    m (single p z) e i j = if p.i = i ∧ p.j = j then z e else 0 := by
  by_cases h : p.i = i ∧ p.j = j
  · obtain ⟨rfl,rfl⟩ := h; simp [m_root,single]
  rw [ite_eq_right h,m_apply]
  split
  · rw [single,ite_eq_right fun he => h ⟨congrArg _ he,congrArg _ he⟩];rfl
  · rfl

lemma single_along (f : R →+* S) (p : b.Root) (z : E → R) :
    (single p z).along f = single p (f ∘ z) := by
  ext; simp [along,shift,single]; split <;> simp

lemma u_single_add (p : b.Root) (t z : E → R) :
    (single p (t+z)).u = (single p t).u * (single p z).u := by
  rw [← u_combine]; congr 1
  have h : m (single p t) * m (single p z) = 0 := by
    ext; rw [Pi.mul_apply,Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [m_single,m_single]; split_ifs with h₁ h₂
      · exact (p.ne (h₂.1.trans h₁.2.symm)).elim
      all_goals simp
  simp only [combine,cross,h]
  ext; simp [read,single]; split <;> simp

def Small (I : Ideal R) (x : b.Strip E R) : Prop := ∀ p e, x p e ∈ I

lemma small_iff (I : Ideal R) :
    x.Small I ↔ Congr I x.u 1 := by
  rw [← u_zero (b:=b),congr_u]
  simp [Small]

variable {x y} {I : Ideal R}

lemma Small.combine (hx : x.Small I) (hy : y.Small I) :
    (x.combine y).Small I := by
  rw [small_iff] at *
  simpa [u_combine] using hx.mul hy

lemma Small.negated (hx : x.Small I) : x.negated.Small I := by
  rw [small_iff] at *
  simpa [u_negated] using hx.inv

end Strip

lemma card_root : Fintype.card b.Root ≤ n^2 :=
  (Fintype.card_subtype_le _).trans (by simp [pow_two])

def pos (n : ℕ) : Bands n where
  wt i := (if i.val = 0 then 1 else 0) - if i.val + 1 = n then 1 else 0
  short _ _ := by split_ifs <;> decide +revert

def rev (b : Bands n) : Bands n where
  wt := -b.wt
  short i j := by simp; have := b.short j i; omega

def std (n : ℕ) (d : Bool) : Bands n := if d then pos n else (pos n).rev

lemma wt_std (d : Bool) (i : Fin n) :
    (std n d).wt i = (if d then id else Neg.neg)
      ((if i.val = 0 then 1 else 0) - if i.val + 1 = n then 1 else 0) := by
  cases d <;> rfl

variable {E : Type} (s : Step n E) (d : Bool)

lemma eta_pos (hr : s.rank = 1) (e : E) (i j : Fin n)
    (he : s.eta d e j < s.eta d e i) :
    (std n d).wt j < (std n d).wt i := by
  classical
  by_cases h : s.factor = e
  · rw [wt_std,wt_std]
    cases d <;> cases hd : s.down <;>
      simp [Step.eta,h,hr,hd] at he ⊢ <;> omega
  · simp [Step.eta,h] at he

lemma eta_root (hr : s.rank = 1) (p : (std n d).Root) (e) :
    s.eta d e p.j ≤ s.eta d e p.i :=
  le_of_not_gt fun h => asymm (eta_pos s d hr _ _ _ h) p.prop

lemma mu_wt (m : E → ℕ) (e i) :
    (if d then Step.blockMu n m else -(Step.blockMu n m)) e i =
      m e * (std n d).wt i := by
  rw [wt_std]
  cases d <;> simp [Step.blockMu] <;> split_ifs <;> simp

end Bands
end OAI.NumberTheory.Langlands.LatticeModifications.Escape
