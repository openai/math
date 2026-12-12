module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.JetPullback
import OAI.NumberTheory.ABC.Witt.WeightsSubst

/-!
## Leading piece of the jet polynomial

For substitutions respecting energy, leading forms with respect to
the weights `energy - 1` transform just by the same-level linear
terms. More precisely, this gives the transformation rule at the
given top weight (thus giving the new leading form if nonzero).
These new weights refine the comparison against individual variables:
under the energy condition, each variable must go to a linear combination
of variables of its level plus lower-weight terms (see `classify`);
we don't need a refinement of a monomial order.

When as in our application the same-level linear terms involve Frobenius,
we further compose leading forms with variable-wise powers ("stretch"),
giving a transformation by plain linear substitution. This is the
polynomial-level calculation, not yet using any ultraproducts.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {J R : Type} {s p : ℕ} [CommRing R]

/-! ## Top at a weight bound -/

section
variable {σ : Type} {w : σ → ℝ} {d e : ℝ} {f g : MvPolynomial σ R}

private abbrev piece (w : σ → ℝ) (d : ℝ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  weightedHomogeneousComponent w d

private theorem coeff_piece (m : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (piece w d f) m =
      if Finsupp.weight w m = d then AddMonoidAlgebra.coeff f m else 0 :=
  coeff_weightedHomogeneousComponent ..

private theorem piece_mul (hf : Deg w d f) (hg : Deg w e g) :
    piece w (d+e) (f*g) = piece w d f * piece w e g := by
  classical
  ext m
  rw [coeff_piece, coeff_mul, coeff_mul, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [coeff_piece, coeff_piece, ← Finset.mem_antidiagonal.mp ht, map_add]
  by_cases hf0 : AddMonoidAlgebra.coeff f t.1 = 0
  · simp [hf0]
  by_cases hg0 : AddMonoidAlgebra.coeff g t.2 = 0
  · simp [hg0]
  rcases (hf _ (mem_support_iff.mpr hf0)).eq_or_lt with h|h
  · simp [h, mul_ite]
  · rw [ite_eq_right h.ne, zero_mul, ite_eq_right (add_lt_add_of_lt_of_le h
      (hg _ (mem_support_iff.mpr hg0))).ne]

private lemma piece_X (i : σ) :
    piece w (w i) (X i : MvPolynomial σ R) = X i :=
  weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_X ..)

private lemma piece_C (a : R) :
    piece w d (C a) = if d = 0 then C a else 0 :=
  weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_C ..)

private theorem piece_sub (hf : Deg w d f) {x : σ → MvPolynomial σ R}
    (hx : ∀ i, Deg w (w i) (x i)) :
    piece w d (aeval x f) = aeval (fun i => piece w (w i) (x i)) (piece w d f) := by
  classical
  induction f using induction_on'' generalizing d with
  | C a =>
    rw [aeval_C, ← C_eq_algebraMap, piece_C]
    split
    · exact (aeval_C ..).symm
    · rw [map_zero]
  | monomial_add a b g ha hb ih hm =>
    have hd : Deg w d (monomial a b) := by
      refine Deg.monomial (hf _ (mem_support_iff.mpr ?_))
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_eq_left rfl,
        notMem_support_iff.mp ha, add_zero]
      exact hb
    have hd' : Deg w d g := by simpa using hf.sub hd
    rw [map_add, map_add, hm hd, ih hd', map_add, map_add]
  | mul_X g i ih =>
    have hg : Deg w (d-w i) g := by
      intro m h
      have h' := hf (m + Finsupp.single i 1)
        (mem_support_iff.mpr (by rw [coeff_mul_X]; exact mem_support_iff.mp h))
      dsimp only at h'
      rw [map_add, Finsupp.weight_single, one_smul] at h'
      exact le_sub_iff_add_le.mpr h'
    rw [map_mul, aeval_X, ← sub_add_cancel d (w i), piece_mul (hg.aeval hx) (hx i),
      piece_mul hg (Deg.X le_rfl), piece_X, map_mul, aeval_X, ih hg]

private theorem exists_bound (w : σ → ℝ) (f : MvPolynomial σ R) :
    ∃ d, Deg w d f ∧ (f ≠ 0 → piece w d f ≠ 0) := by
  by_cases hf : f = 0
  · subst f; exact ⟨0, Deg.zero, by simp⟩
  obtain ⟨m, hm, hd⟩ := f.support.exists_max_image (Finsupp.weight w)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa using hf))
  refine ⟨_, hd, fun _ h => mem_support_iff.mp hm ?_⟩
  simpa only [coeff_piece, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    congrArg (fun q : MvPolynomial σ R => AddMonoidAlgebra.coeff q m) h

end

/-! ## Variable-wise expansion -/

section
variable {σ : Type} (k : σ → ℕ)

private def stretch : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X i ^ k i


private lemma stretch_X (i : σ) : stretch k (X i : MvPolynomial σ R) = X i ^ k i :=
  aeval_X ..

private def scale : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun m := Finsupp.onFinset m.support (fun i => k i * m i) (by simp)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

private lemma scale_apply (m : σ →₀ ℕ) (i : σ) : scale k m i = k i * m i := rfl

private lemma stretch_map :
    stretch (R := R) k = AddMonoidAlgebra.mapDomainAlgHom R R (scale k) := by
  ext i : 1
  rw [stretch_X, X_pow_eq_monomial]
  have : scale k (Finsupp.single i 1) = Finsupp.single i (k i) := by
    ext j
    by_cases hij : i = j <;> simp [scale_apply, hij]
  rw [← this]
  exact AddMonoidAlgebra.mapDomain_single.symm

private lemma coeff_stretch (hk : ∀ i, k i ≠ 0) (m : σ →₀ ℕ) (f : MvPolynomial σ R) :
    AddMonoidAlgebra.coeff (stretch k f) (scale k m) = AddMonoidAlgebra.coeff f m := by
  have inj : Function.Injective (scale k) := fun _ _ h =>
    Finsupp.ext fun i => mul_left_cancel₀ (hk i) (DFunLike.congr_fun h i)
  rw [stretch_map]
  exact Finsupp.mapDomain_apply_of_injective inj (AddMonoidAlgebra.coeff f) m

private lemma coeff_stretch_zero {m : σ →₀ ℕ} (hm : m ∉ Set.range (scale k))
    (f : MvPolynomial σ R) : AddMonoidAlgebra.coeff (stretch k f) m = 0 := by
  rw [stretch_map]
  exact Finsupp.mapDomain_of_notMem_range (AddMonoidAlgebra.coeff f) _ hm

end

/-! ## Refining energy -/

local notation "Vars" => Slots s × J
local notation "Vl" => MvPolynomial (Slots s × J) R


private def fine (p : ℕ) : Vars → ℝ := Ewt p - 1
private def kpow (p : ℕ) (v : Vars) : ℕ := p ^ v.1.val.val

variable [Fact p.Prime]

omit [Fact p.Prime] in
private lemma E_lower (v : Vars) : (kpow p v : ℝ) ≤ Ewt p v := by
  have : (1 : ℝ) ≤ v.1.val.val := by exact_mod_cast v.1.property
  unfold kpow Ewt
  rw [Nat.cast_pow]
  exact le_mul_of_one_le_left (by positivity) this

private lemma fine_pos (v : Vars) : 0 < fine p v := by
  have h : 1 < kpow p v := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt v.1.property.ne'
  exact sub_pos.mpr (lt_of_lt_of_le (show (1 : ℝ) < _ by exact_mod_cast h) (E_lower v))

private lemma E_inj {v w : Vars} (h : Ewt p v = Ewt p w) : v.1 = w.1 := by
  exact Subtype.ext (Fin.ext ((strictMono_energy p).injective h))

private lemma classify {l : Slots s} {j : J} {m : Vars →₀ ℕ}
    (hm : Finsupp.weight (Ewt p) m ≤ Ewt p (l, j)) :
    Finsupp.weight (fine p) m < fine p (l, j) ∨ ∃ k : J, m = Finsupp.single (l, k) 1 := by
  by_cases hm0 : m.degree = 0
  · left; rw [(Finsupp.degree_eq_zero_iff _).mp hm0, map_zero]; exact fine_pos _
  rw [fine, weight_sub, weight_one, Pi.sub_apply, Pi.one_apply]
  rcases (Nat.one_le_iff_ne_zero.mpr hm0).lt_or_eq with hd | hd
  · exact Or.inl (add_lt_add_of_le_of_lt hm (neg_lt_neg (by exact_mod_cast hd)))
  rw [← hd, Nat.cast_one]
  rcases hm.lt_or_eq with h | h
  · exact Or.inl (by simpa using h)
  right
  have hlin : m ∈ Set.range (fun v => Finsupp.single v 1) := by
    rw [Finsupp.range_single_one]; exact hd.symm
  obtain ⟨⟨l', k⟩, rfl⟩ := hlin
  rw [Finsupp.weight_single, one_smul] at h
  have e : l' = l := E_inj h
  exact ⟨k, by rw [e]⟩

private lemma fine_deg {v : Vars} {f : Vl} (h : Deg (Ewt p) (Ewt p v) f) :
    Deg (fine p) (fine p v) f := by
  intro m hm
  rcases classify (h m hm) with he|⟨_, rfl⟩
  · exact he.le
  · rw [Finsupp.weight_single, one_smul]
    exact le_rfl

private lemma fine_piece [Fintype J] {l : Slots s} {j : J} {f : Vl}
    (h : Deg (Ewt p) (Ewt p (l, j)) f) :
    piece (fine p) (fine p (l, j)) f =
      ∑ k, C (AddMonoidAlgebra.coeff f (Finsupp.single (l, k) 1)) * X (l, k) := by
  classical
  ext m
  rw [coeff_piece, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hm : ∃ k : J, m = Finsupp.single (l, k) 1
  · obtain ⟨k, rfl⟩ := hm
    rw [Finsupp.weight_single, one_smul, ite_eq_left (by rfl)]
    simp [coeff_single_X]
  rw [Finset.sum_eq_zero (fun k _ => by
    rw [coeff_X, ite_eq_right (fun e => hm ⟨k, e.symm⟩), mul_zero])]
  split
  · rename_i he
    exact notMem_support_iff.mp fun h' => ((classify (h m h')).resolve_right hm).ne he
  · rfl

/-! ## The symbol -/

/-- Leading form for the new weights, stretched. At zero, returns zero. -/
public def symbol (p : ℕ) (f : Vl) : Vl :=
  stretch (kpow p) (piece (fine p) (exists_bound (fine p) f).choose f)

private lemma kpow_ne (v : Vars) : kpow p v ≠ 0 :=
  pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero

public theorem symbol_ne {f : Vl} (hf : f ≠ 0) : symbol p f ≠ 0 := by
  intro he
  apply (exists_bound (fine p) f).choose_spec.2 hf
  ext m
  unfold symbol at he
  rw [← coeff_stretch (kpow p) kpow_ne, he]
  simp

omit [Fact p.Prime] in
public theorem symbol_degree {f : Vl} {n : ℕ} (hf : Deg (Ewt p) n f) :
    (symbol p f).totalDegree ≤ n := by
  unfold symbol stretch
  have hd (d : ℝ) : Deg (Ewt p) n (piece (fine p) d f) := by
    intro m hm
    refine hf m (mem_support_iff.mpr fun hzero => mem_support_iff.mp hm ?_)
    rw [coeff_piece, hzero, ite_self]
  refine (deg_one_nat_iff _).mp ((hd _).aeval fun v => ?_)
  have hX : Deg 1 1 (X v : Vl) := Deg.X le_rfl
  exact (hX.pow (kpow p v)).mono (by simpa using E_lower (p := p) v)

/-- The symbol has a transition property: in new coordinates, its coefficients
are still (zero or) coefficients of the given polynomial in those coordinates. -/
public theorem symbol_transition [CharP R p] [Fintype J] {x : Vars → Vl}
    (hx : ∀ v, Deg (Ewt p) (Ewt p v) (x v))
    (A : J → J → R)
    (ha : ∀ l j k, AddMonoidAlgebra.coeff (x (l, j)) (Finsupp.single (l, k) 1) =
      A j k ^ p ^ l.val.val)
    (L : Vl →ₐ[R] Vl)
    (hL : ∀ l j, L (X (l, j)) = ∑ k, C (A j k) * X (l, k))
    (f : Vl) (m : Vars →₀ ℕ) :
    AddMonoidAlgebra.coeff (L (symbol p f)) m = 0 ∨
      ∃ m', AddMonoidAlgebra.coeff (L (symbol p f)) m = AddMonoidAlgebra.coeff (aeval x f) m' := by
  have comm : L.comp (stretch (kpow p)) =
      (stretch (kpow p)).comp (aeval (fun v => piece (fine p) (fine p v) (x v))) := by
    ext ⟨l, j⟩ : 1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, stretch_X, map_pow, hL, aeval_X,
      fine_piece (hx (l, j)), kpow, sum_pow_char_pow, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, map_mul, stretch_X, ha]
    rw [← map_pow, show stretch _ (C _) = _ from (stretch _).commutes _]
    rfl
  rw [symbol, ← AlgHom.comp_apply, comm, AlgHom.comp_apply,
    ← piece_sub (exists_bound (fine p) f).choose_spec.1 (fun v => fine_deg (hx v))]
  by_cases hm : m ∈ Set.range (scale (kpow p))
  · obtain ⟨m', rfl⟩ := hm
    rw [coeff_stretch _ kpow_ne, coeff_piece]
    split
    · exact Or.inr ⟨m', rfl⟩
    · exact Or.inl rfl
  · exact Or.inl (coeff_stretch_zero _ hm _)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
