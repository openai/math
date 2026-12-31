module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Augment
public import OAI.NumberTheory.Langlands.AG.GD.Extraction

/-!
# Virtually p jet actions: finite range on graded pieces

Suppose a jet group acts faithfully on finitely many vertex lattices at
some finite level. Suppose the actions on residue spaces preserve certain
coordinate subspaces with finite range on subquotients, enough to cover
every basis vector in one subquotient. Then the group is virtually p.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open Set AG

variable {Γ ι : Type} [Group Γ]

public structure Band (n : ℕ) (A : Type) [Semiring A]
    (m : Γ →* Matrix (Fin n) (Fin n) A) where
  lo : ℕ
  hi : ℕ
  left (g : Γ) (i j : Fin n) (hi : lo ≤ i) (hj : (j:ℕ) < lo) : m g i j = 0
  right (g : Γ) (i j : Fin n) (h : hi ≤ i) (hj : (j:ℕ) < hi) : m g i j = 0
  bound (i j : Fin n) (li : lo ≤ i) (ui : (i:ℕ) < hi) (lj : lo ≤ j) (uj : (j:ℕ) < hi) :
    (range fun g => m g i j).Finite

namespace Band
variable {n : ℕ} {A : Type} [Semiring A]
  {m : Γ →* Matrix (Fin n) (Fin n) A} (b : Band n A m)

abbrev S := { i : Fin n // b.lo ≤ i ∧ (i:ℕ) < b.hi }

def block : Γ →* Matrix b.S b.S A where
  toFun g := (m g).submatrix Subtype.val Subtype.val
  map_one' := by rw [map_one, Matrix.submatrix_one _ Subtype.val_injective]
  map_mul' g h := by
    rw [map_mul]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun k : Fin n => b.lo ≤ k ∧ (k:ℕ) < b.hi)]
    convert add_zero _ using 1
    congr 1
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases kl : (k.val:ℕ) < b.lo
    · rw [b.left _ _ _ i.property.1 kl, zero_mul]
    · rw [b.right _ _ _ (not_lt.mp (fun hk => k.property ⟨not_lt.mp kl,hk⟩))
        j.property.2, mul_zero]

lemma strict (g) (h : b.block g = 1) (i j : Fin n)
    (li : b.lo ≤ i) (ui : (i:ℕ) < b.hi) (le : j ≤ i) :
    m g i j = (1 : Matrix (Fin n) (Fin n) A) i j := by
  by_cases lj : b.lo ≤ j
  · rw [← Matrix.submatrix_one (Subtype.val : b.S → Fin n) Subtype.val_injective] at h
    exact Matrix.ext_iff.mpr h ⟨i,li,ui⟩ ⟨j,lj,lt_of_le_of_lt le ui⟩
  · rw [b.left _ _ _ li (lt_of_not_ge lj), Matrix.one_apply_ne (by rintro rfl; exact lj li)]

end Band

omit [Group Γ] in
lemma fin_pi [Finite ι] {M : ι → Type} (f : Γ → ∀ i, M i)
    (h : ∀ i, (range fun g => f g i).Finite) : (range f).Finite :=
  (Finite.pi h).subset (by rintro _ ⟨g,rfl⟩ i _; exact ⟨g,rfl⟩)

lemma of_fin {M : Type} [Monoid M] (p : ℕ) (f : Γ →* M)
    (h : (range f).Finite)
    (tors : ∀ g, f g = 1 → ∃ n : ℕ, g^(p^n) = 1) :
    GD.VirtuallyP p Γ := by
  let φ := f.toHomUnits
  refine ⟨φ.ker, inferInstance, ?_, fun g hg =>
    tors g (congrArg Units.val (show φ g = 1 from hg))⟩
  have hf : (range φ).Finite :=
    .of_finite_image (by rw [← range_comp]; exact h) Units.val_injective.injOn
  have : Finite φ.range := hf
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv

variable {R : Ground} {l : ℕ} {A : R.Alg} [PerfectRing A R.p]

public lemma virtually [Finite ι] (n : ι → ℕ) (hl : 0 < (l:ℕ∞))
    (m : ∀ i, Γ →* Matrix (Fin (n i)) (Fin (n i)) (R.Jet l A))
    (faith : ∀ g, (∀ i, m i g = 1) → g = 1)
    (cover : ∀ i (r : Fin (n i)), ∃ b : Band (n i) A
      ((R.digit₀ hl A).mapMatrix.toMonoidHom.comp (m i)),
      b.lo ≤ r ∧ (r:ℕ) < b.hi) :
    GD.VirtuallyP R.p Γ := by
  choose b lo hi using cover
  let := Fintype.ofFinite ι
  refine of_fin _ (MonoidHom.pi fun i => MonoidHom.pi fun r => (b i r).block) ?_ ?_
  · refine fin_pi _ fun i => fin_pi _ fun r => fin_pi _ fun a => fin_pi _ fun c => ?_
    exact (b i r).bound _ _ a.prop.1 a.prop.2 c.prop.1 c.prop.2
  · intro g h
    refine ⟨(Finset.univ.sup n) + l, faith _ fun i => ?_⟩
    obtain ⟨x,hx⟩ : R.p^(n i+l) ∣ R.p^((Finset.univ.sup n)+l) :=
      pow_dvd_pow _ (Nat.add_le_add_right
        (Finset.le_sup (f:=n) (Finset.mem_univ i)) _)
    rw [map_pow, hx, pow_mul, strict_pow (hl:=hl), one_pow]
    intro r c le
    rw [Matrix.sub_apply, sub_eq_zero]
    exact (b i r).strict g (congrFun (congrFun h i) r) r c (lo i r) (hi i r) le

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
