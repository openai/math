module

public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Ideal.Basic

/-!
# Windows and shortening matrices

For the ordinary binary-form algebra (§15-17). We do polynomial
multiplication *before* any passing to homogeneous pieces (or their duals).
This helps with identities on duals from ideal membership: no degree
bounds on the witnesses needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open AddMonoidAlgebra

variable {M : Type} [AddCommMonoid M] {R : Type} [CommRing R]
  {I J K : Type}

variable (u : I ↪ M) (v : J ↪ M)

/-- Matrix from window `u` to window `v`: dual of multiplication by `f`. -/
def cutM (f : R[M]) : Matrix J I R :=
  .of fun j i => (single (v j) 1 * f).coeff (u i)

/-- Multiplication respects both window and complement. -/
def Fits (f : R[M]) : Prop :=
  ∀ ⦃a⦄, f.coeff a ≠ 0 → ∀ b, b + a ∈ Set.range u ↔ b ∈ Set.range v

variable {u v}
variable {w : K ↪ M} {f g : R[M]}

lemma coeff_mul_ne {a : M} (h : (f * g).coeff a ≠ 0) :
    ∃ b, f.coeff b ≠ 0 ∧ ∃ c, g.coeff c ≠ 0 ∧ b + c = a := by
  classical
  simpa only [Finsupp.mem_support_iff] using
    Finset.mem_add.mp (support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr h))

omit [AddCommMonoid M] in
lemma coeff_single_ne {a b : M} {r : R} (h : (single a r).coeff b ≠ 0) : b = a := by
  classical
  by_contra hh
  simp [Ne.symm hh] at h

/-- Support constraint. -/
def On (p : M → Prop) (f : R[M]) : Prop := ∀ ⦃a⦄, f.coeff a ≠ 0 → p a

section

variable {p q : M → Prop}

omit [AddCommMonoid M] in
lemma On.mono (hf : On p f) (h : ∀ ⦃a⦄, p a → q a) : On q f := fun _ hne => h (hf hne)

omit [AddCommMonoid M] in
lemma On.single {a : M} {r : R} (h : p a) : On p (single a r) := fun _ hh => coeff_single_ne hh ▸ h

lemma On.zero : On p (0 : R[M]) := by simp [On]

omit [AddCommMonoid M] in
lemma On.neg (hf : On p f) : On p (-f) := by simpa [On]

lemma On.add (hf : On p f) (hg : On p g) : On p (f + g) := by
  intro a h
  by_cases h' : f.coeff a ≠ 0
  · exact hf h'
  · exact hg (by simpa [not_not.1 h'] using h)

lemma On.sub (hf : On p f) (hg : On p g) : On p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma On.sum (s : Finset I) {F : I → R[M]} (h : ∀ i ∈ s, On p (F i)) : On p (∑ i ∈ s, F i) :=
  Finset.sum_induction F (On p) (fun _ _ => On.add) .zero h

lemma On.mul {r : M → Prop} (hf : On p f) (hg : On q g)
    (h : ∀ {a b}, p a → q b → r (a + b)) : On r (f * g) := by
  intro _ hx
  obtain ⟨a, ha, b, hb, rfl⟩ := coeff_mul_ne hx
  exact h (hf ha) (hg hb)

end

lemma Fits.mul (hg : Fits v w g) (hf : Fits u v f) : Fits u w (g * f) :=
  On.mul hg hf (by
    intro _ _ ha hb x
    rw [← add_assoc, hb, ha])

def readW (u : I ↪ M) : R[M] →ₗ[R] (I → R) where
  toFun f i := f.coeff (u i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cutM_row (f : R[M]) (j : J) :
    cutM u v f j = readW u (single (v j) 1 * f) := rfl

omit [AddCommMonoid M] in
lemma readW_apply (u : I ↪ M) (f : R[M]) (i : I) : readW u f i = f.coeff (u i) := rfl

section

variable [Fintype I]

def writeW (u : I ↪ M) (x : I → R) : R[M] :=
  ∑ i, x i • single (u i) (1 : R)

set_option backward.isDefEq.respectTransparency.types false in
lemma readW_writeW (u : I ↪ M) (x : I → R) : readW u (writeW u x) = x := by
  classical
  ext i
  simp [readW_apply, writeW, coeff_sum, Finsupp.single_apply]

lemma writeW_on (u : I ↪ M) (x : I → R) : On (· ∈ Set.range u) (writeW u x) := by
  apply On.sum
  intro i _
  rw [AddMonoidAlgebra.smul_single]
  exact On.single (Set.mem_range_self _)

lemma writeW_readW (hf : On (· ∈ Set.range u) f) : writeW u (readW u f) = f := by
  ext a
  by_cases h : a ∈ Set.range u
  · obtain ⟨i, rfl⟩ := h
    exact congrFun (readW_writeW u (readW u f)) i
  trans 0
  · by_contra hh
    exact h (writeW_on u (readW u f) hh)
  · symm
    by_contra hh
    exact h (hf hh)

end

set_option backward.isDefEq.respectTransparency.types false in
lemma cutM_write [Fintype J] (f : R[M]) (x : J → R) :
    readW u (writeW v x * f) = ∑ j, x j • cutM u v f j := by
  simp only [writeW, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, cutM_row]

lemma Fits.acts [Fintype J] (hf : Fits u v f) (g : R[M]) :
    readW u (g * f) = ∑ j, (readW v g j) • cutM u v f j := by
  rw [← cutM_write]
  apply sub_eq_zero.mp
  rw [← map_sub, ← sub_mul]
  ext i
  simp only [readW_apply, Pi.zero_apply]
  by_contra h
  obtain ⟨a, ha, b, hb, he⟩ := coeff_mul_ne h
  obtain ⟨j, rfl⟩ := (hf hb a).mp (he ▸ Set.mem_range_self i)
  apply ha
  rw [← readW_apply, map_sub, readW_writeW, sub_self]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma Fits.cutM_mul [Fintype J] (hf : Fits u v f) (g : R[M]) (w : K ↪ M) :
    cutM u w (g * f) = cutM v w g * cutM u v f := by
  ext k i
  simp only [Matrix.mul_apply, cutM_row]
  rw [← mul_assoc, hf.acts, Finset.sum_apply]
  rfl

section
variable (u v)
def cutML : R[M] →ₗ[R] Matrix J I R where
  toFun := cutM u v
  map_add' _ _ := by ext; simp [cutM, mul_add]
  map_smul' _ _ := by ext; simp [cutM]

lemma cutM_add (f g : R[M]) : cutM u v (f + g) = cutM u v f + cutM u v g :=
  map_add (cutML ..) _ _

lemma cutM_smul (r : R) (f : R[M]) : cutM u v (r • f) = r • cutM u v f :=
  map_smul (cutML ..) _ _

lemma cutM_single [DecidableEq M] (a : M) (r : R) (j : J) (i : I) :
    cutM u v (single a r) j i = if v j + a = u i then r else 0 := by
  simp [cutM, Finsupp.single_apply]

lemma cutM_one [DecidableEq I] : cutM u u (1 : R[M]) = 1 := by
  classical
  ext
  simp [cutM, Finsupp.single_apply, Matrix.one_apply]

end

/-- Polynomials whose multiples all land in a given row submodule after restriction
to window `u`. This makes all kernel containments ideal-theoretic. -/
def killsId (u : I ↪ M) (T : Submodule R (I → R)) : Ideal R[M] where
  carrier := {f | ∀ g : R[M], readW u (g * f) ∈ T}
  add_mem' hf hg g := by
    rw [mul_add, map_add]
    exact T.add_mem (hf g) (hg g)
  zero_mem' g := by simp
  smul_mem' r _ h g := by
    rw [smul_eq_mul, ← mul_assoc]
    apply h

lemma kills_rows {T : Submodule R (I → R)} (h : f ∈ killsId u T) (v : J ↪ M) (j : J) :
    cutM u v f j ∈ T := h _

lemma Fits.kills [Fintype J] (hf : Fits u v f) {T : Submodule R (I → R)}
    (h : ∀ j, cutM u v f j ∈ T) : f ∈ killsId u T := by
  intro g
  rw [hf.acts]
  exact T.sum_mem fun j _ => T.smul_mem _ (h j)

lemma Fits.kills_of_dvd [Fintype J] (hf : Fits u v f) {T : Submodule R (I → R)}
    (h : ∀ j, ∃ p : R[M], p ∣ single (v j) 1 ∧ p * f ∈ killsId u T) : f ∈ killsId u T := by
  apply hf.kills
  intro j
  obtain ⟨p, ⟨q, hq⟩, hp⟩ := h j
  rw [cutM_row, hq, mul_comm p, mul_assoc]
  exact hp q

lemma Fits.rows_linearIndependent [Fintype I] [Fintype J] [NoZeroDivisors R[M]]
    (hf : Fits u v f) (hn : f ≠ 0) : LinearIndependent R (cutM u v f) := by
  erw [Fintype.linearIndependent_iff]
  intro x hx
  rw [← cutM_write] at hx
  have hw : On (· ∈ Set.range u) (writeW v x * f) :=
    On.mul (writeW_on v x) hf (fun ha hb => (hb _).mpr ha)
  have he := (writeW_readW hw).symm
  rw [hx, show writeW u (0 : I → R) = 0 by simp [writeW]] at he
  rw [← readW_writeW v x, (mul_eq_zero.mp he).resolve_right hn, map_zero]
  exact fun _ => rfl

lemma cutM_map {S : Type} [CommRing S] (σ : R →+* S) (f : R[M]) :
    cutM u v (mapRingHom _ σ f) = (cutM u v f).map σ := by
  ext
  simp only [cutM, Matrix.of_apply, Matrix.map_apply]
  rw [← coeff_mapRingHom, map_mul, mapRingHom_single, map_one]

lemma On.map {S : Type} [CommRing S] {p} (hf : On p f) (σ : R →+* S) :
    On p (mapRingHom _ σ f) := by
  intro a ha
  apply hf
  exact fun h => ha (by rw [coeff_mapRingHom, h, map_zero])

variable {N L : Type} [AddCommMonoid N]

lemma On.embed {p q} (hf : On p f) (e : M →+ N) (h : ∀ {a}, p a → q (e a)) :
    On q (mapDomainRingHom _ e f) := by
  classical
  intro b hb
  change f.coeff.mapDomain e b ≠ 0 at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hb))
  exact h (hf (Finsupp.mem_support_iff.mp ha))

lemma embed_single (e : M →+ N) (a : M) (r : R) :
    mapDomainRingHom _ e (single a r) = single (e a) r := by
  ext
  change (Finsupp.single a r).mapDomain e _ = _
  rw [Finsupp.mapDomain_single, coeff_single]

set_option backward.isDefEq.respectTransparency.types false in
lemma cutM_embed {u' : K ↪ N} {v' : L ↪ N} {e : M →+ N}
    {P : Prop} [Decidable P] {i : I} {j : J} {i' : K} {j' : L}
    (h : ∀ a, v' j' + e a = u' i' ↔ v j + a = u i ∧ P) :
    cutM u' v' (mapDomainRingHom _ e f) j' i' = if P then cutM u v f j i else 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [cutM]
  | add x y hx hy =>
    simp only [map_add, cutM_add, Matrix.add_apply, hx, hy]
    split <;> simp
  | single =>
    rw [embed_single, cutM_single, h, cutM_single]
    split_ifs <;> simp_all

open scoped Kronecker

/-- Include variables of the first (resp. second) factor. -/
def injL : R[M] →+* R[M × N] := mapDomainRingHom _ (AddMonoidHom.inl ..)
def injR : R[N] →+* R[M × N] := mapDomainRingHom _ (AddMonoidHom.inr ..)

omit [AddCommMonoid M] [AddCommMonoid N] in
lemma range_prod {w : K ↪ N} (a : M) (b : N) :
    (a, b) ∈ Set.range (u.prodMap w) ↔ a ∈ Set.range u ∧ b ∈ Set.range w := by
  simp [Set.mem_range]

lemma Fits.left (hf : Fits u v f) (w : K ↪ N) :
    Fits (u.prodMap w) (v.prodMap w) (injL f) := by
  refine On.embed hf (AddMonoidHom.inl M N) ?_
  rintro a ha ⟨b, c⟩
  change (b + a, c + 0) ∈ _ ↔ _
  rw [range_prod, range_prod, add_zero, ha]

lemma Fits.right (hf : Fits u v f) (w : K ↪ N) :
    Fits (w.prodMap u) (w.prodMap v) (injR f) := by
  refine On.embed hf (AddMonoidHom.inr N M) ?_
  rintro a ha ⟨c, b⟩
  change (c + 0, b + a) ∈ _ ↔ _
  rw [range_prod, range_prod, add_zero, ha]

lemma cutM_left [DecidableEq K] (f : R[M]) (w : K ↪ N) :
    cutM (u.prodMap w) (v.prodMap w) (injL f) = cutM u v f ⊗ₖ 1 := by
  ext ⟨j, j'⟩ ⟨i, i'⟩
  rw [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  unfold injL
  exact cutM_embed (by simp)

lemma cutM_right [DecidableEq K] (f : R[M]) (w : K ↪ N) :
    cutM (w.prodMap u) (w.prodMap v) (injR f) = 1 ⊗ₖ cutM u v f := by
  ext ⟨j', j⟩ ⟨i', i⟩
  rw [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  unfold injR
  exact cutM_embed (by simp [and_comm])

lemma injL_single (a : M) (r : R) :
    (injL (single a r) : R[M × N]) = single (a, 0) r :=
  embed_single (AddMonoidHom.inl M N) _ _

lemma injR_single (a : N) (r : R) :
    (injR (single a r) : R[M × N]) = single (0, a) r :=
  embed_single (AddMonoidHom.inr M N) _ _
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
