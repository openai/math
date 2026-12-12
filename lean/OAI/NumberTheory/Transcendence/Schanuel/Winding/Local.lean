module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Bounded

/-!
# Localizing the seam discrepancy

If the gate degree (and that of its inverse) costs at most fraction α of
the mode count, the relative gate `loop⁻¹ * wind` acts trivially off a seam
of asymptotic width fraction 2α. See `seam`.

Bookkeeping uses an orthogonal projection onto a smaller register.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Matrix Window Presentation Pairing Filter Topology
open scoped Polynomial Kronecker

/-! ### Localized operators -/

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

/-- Projector onto bulk when p projects onto seam. -/
def bulk (p : Matrix Y X ℂ) : Matrix X X ℂ :=
  1 - pᴴ * p

/-- The matrix is trivial on bulk, on both sides. -/
def Localized (p : Matrix Y X ℂ) (M : Matrix X X ℂ) : Prop :=
  bulk p * M = bulk p ∧ M * bulk p = bulk p

/-- Compression to seam. -/
def compress (p : Matrix Y X ℂ) (M : Matrix X X ℂ) : Matrix Y Y ℂ :=
  p * M * pᴴ

variable {p : Matrix Y X ℂ} {M : Matrix X X ℂ}

lemma Localized.commutes (h : Localized p M) : (pᴴ * p) * M = M * (pᴴ * p) := by
  have e := h.1.trans h.2.symm
  simpa [bulk, Matrix.mul_sub, Matrix.sub_mul] using e

lemma Localized.inverse {N : Matrix X X ℂ} (h : Localized p M)
    (hi : M * N = 1) : Localized p N := by
  constructor
  · calc
      _ = (bulk p * M) * N := by rw [h.1]
      _ = _ := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  · calc
      _ = N * (M * bulk p) := by rw [h.2]
      _ = _ := by rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hi, Matrix.one_mul]

variable [DecidableEq Y]

lemma Localized.drop (h : Localized p M) (hp : p * pᴴ = 1) :
    p * M = compress p M * p := by
  rw [compress, Matrix.mul_assoc, Matrix.mul_assoc, ← h.commutes,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul]

lemma Localized.includeMat (h : Localized p M) (hp : p * pᴴ = 1) :
    M * pᴴ = pᴴ * compress p M := by
  rw [compress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.commutes,
    Matrix.mul_assoc, Matrix.mul_assoc, hp, Matrix.mul_one]

lemma Localized.compress_inverse (h : Localized p M) (hp : p * pᴴ = 1)
    {N : Matrix X X ℂ} (hi : M * N = 1) :
    compress p M * compress p N = 1 := by
  rw [show compress p N = p * N * pᴴ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.drop hp,
    Matrix.mul_assoc p, hi, Matrix.mul_one, hp]

end

variable {ι : Type} {w : ThermalScale ι}

lemma boundedSurj_compress {X Y : Reg ι} {p : Mats Y.toFrame X} {M} {b}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hloc : ∀ i, Localized (p i) (M i))
    (hf : BoundedSurj w X X M b) : BoundedSurj w Y Y (fun i => compress (p i) (M i)) b := by
  obtain ⟨N,hN,hF⟩ := hf.has_right
  have e : Fare w p 0 := .orth hp
  exact ⟨.refl _,
    ((e.mul hf.fare).mul e.conjTranspose).mono (by simp), _,
    fun i => (hloc i).compress_inverse (hp i) (hN i),
    ((e.mul hF).mul e.conjTranspose).mono (by simp)⟩

section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

omit [Fintype X] in
open Classical in
lemma bulk_rd (f : Y → X) (hf : Function.Injective f) :
    bulk (rd f) = diagonal (fun x => if x ∈ Set.range f then 0 else 1) := by
  ext i j
  by_cases h : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := h
    simp only [bulk, Matrix.sub_apply, mul_apply, rd_adjoint_apply, hf.eq_iff, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [rd_apply, one_apply, diagonal_apply]
  · simp [bulk, mul_apply, rd_apply, show ∀ k, f k ≠ i from fun _ e => h ⟨_,e⟩,
      one_apply, diagonal_apply]

lemma localized_rd (f : Y → X) (hf : Function.Injective f) {M : Matrix X X ℂ}
    (h : ∀ i j, i ∉ Set.range f ∨ j ∉ Set.range f →
      M i j = (1 : Matrix X X ℂ) i j) :
    Localized (rd f) M := by
  constructor
  · conv_rhs => rw [← Matrix.mul_one (bulk (rd f))]
    ext i j
    rw [bulk_rd f hf, diagonal_mul, diagonal_mul]
    by_cases hi : i ∈ Set.range f
    · simp [hi]
    rw [h _ _ (Or.inl hi)]
  · conv_rhs => rw [← Matrix.one_mul (bulk (rd f))]
    ext i j
    rw [bulk_rd f hf, mul_diagonal, mul_diagonal]
    by_cases hj : j ∈ Set.range f
    · simp [hj]
    rw [h _ _ (Or.inr hj)]

end

/-! ### Relative gate and seam -/

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Relative gate carrying the seam operator, so that
`loop * relative = wind`. -/
def relative (r : ℝ) (n : ℕ) (g : PolyGate X) : Matrix (Fin n × X) (Fin n × X) ℂ :=
  loop r n (g⁻¹).val * wind r n g.val

lemma loop_relative (r : ℝ) (n : ℕ) (g : PolyGate X) :
    loop r n g.val * relative r n g = wind r n g.val := by
  rw [relative, ← Matrix.mul_assoc, ← loop_mul, Units.mul_inv, loop_one, Matrix.one_mul]

variable {n d : ℕ}

/-- Read first and last d positions. -/
def edge (h : 2*d ≤ n) (i : Fin (2*d)) : Fin n :=
  ⟨if i.val < d then i.val else i.val + (n - 2*d), by split <;> omega⟩

lemma edge_inj (h : 2*d ≤ n) : Function.Injective (edge h) := by
  intro i j he
  simp only [Fin.ext_iff, edge] at he ⊢
  split_ifs at he <;> omega

omit [Fintype X] [DecidableEq X] in
lemma outside_edge (h : 2*d ≤ n) (i : Fin n × X)
    (hi : i ∉ Set.range (Prod.map (edge h) id)) :
    d ≤ i.1.val ∧ i.1.val + d < n := by
  constructor
  · by_contra! e
    exact hi ⟨(⟨i.1.val, by omega⟩, i.2),
      Prod.ext (Fin.ext (ite_eq_left e)) rfl⟩
  · by_contra! e
    apply hi
    refine ⟨(⟨i.1.val - (n - 2*d), by omega⟩, i.2), Prod.ext (Fin.ext ?_) rfl⟩
    simp only [Prod.map_fst, edge]
    split <;> omega

lemma localized_relative (r : ℝ) (h : 2*d ≤ n) (g : PolyGate X)
    (hg : ∀ x y, (g.val x y).natDegree ≤ d)
    (hg' : ∀ x y, ((g⁻¹).val x y).natDegree ≤ d) :
    Localized (rd (edge h) ⊗ₖ (1 : Matrix X X ℂ)) (relative r n g) := by
  rw [rd_tensor]
  apply localized_rd _ ((edge_inj h).prodMap Function.injective_id)
  intro i j e
  exact off_seam_relative r n _ _ g.inv_mul d hg' hg _ _
    (e.imp (fun hi => (outside_edge h _ hi).1) (fun hj => (outside_edge h _ hj).2))

end

lemma localized_one {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    Localized (1 : Matrix X X ℂ) M := by simp [Localized, bulk]

variable {X : Reg ι} {g : ∀ i, PolyGate (X i)} {r B : ℝ}

lemma Valid.boundedSurj_relative (h : Valid w X r g B) (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X)
      (fun i => relative r (n i) (g i)) (B+B) :=
  (h.boundedSurj_wind n).trans (h.inv.boundedSurj_loop n)

/-- The small degree hypothesis. -/
def Thin (w : ThermalScale ι) (X : Reg ι) (g : ∀ i, PolyGate (X i))
    (n : ι → ℕ) (a : ℝ) : Prop :=
  ∀ᶠ i in w.U, ∀ x y,
    ((g i).val x y).natDegree ≤ a * (n i : ℝ) ∧
    (((g i)⁻¹).val x y).natDegree ≤ a * (n i : ℝ)

/-- Localization to a seam of relative size twice the degree fraction. -/
lemma seam {n : ι → ℕ} [∀ i, NeZero (n i)] {a : ℝ}
    (h : Thin w X g n a) (ha : 0 < a) (ha' : 2*a ≤ 1)
    (hn : Tendsto n w.U atTop) (r : ℝ) :
    ∃ (J : Reg ι) (p : Mats J.toFrame (rack n)),
      Tendsto (fun i => J.dim i / (rack n).dim i) w.U (𝓝 (2*a)) ∧
      (∀ i, p i * (p i)ᴴ = 1) ∧
      (∀ i, Localized (p i ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (relative r (n i) (g i))) := by
  let d i := ⌊a * (n i : ℝ)⌋₊
  have hd (i) : 2*d i ≤ n i := by
    have hd : (d i : ℝ) ≤ a * (n i : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show 2*(d i : ℝ) ≤ n i by
      linarith only [hd, mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (n i))])
  let good (i) := 0 < d i ∧
    (∀ x y, ((g i).val x y).natDegree ≤ d i) ∧
    (∀ x y, (((g i)⁻¹).val x y).natDegree ≤ d i)
  have hn' : Tendsto (fun i => (n i : ℝ)) w.U atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hgood : ∀ᶠ i in w.U, good i := by
    filter_upwards [h, (hn'.const_mul_atTop ha).eventually (eventually_ge_atTop 1)] with i hi h1
    exact ⟨Nat.floor_pos.mpr h1, fun x y => Nat.le_floor (hi x y).1,
      fun x y => Nat.le_floor (hi x y).2⟩
  have main (i) : ∃ m : ℕ, ∃ p : Matrix (Fin m) (Fin (n i)) ℂ,
      NeZero m ∧ (good i → m = 2*d i) ∧ p * pᴴ = 1 ∧
      Localized (p ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (relative r (n i) (g i)) := by
    by_cases hi : good i
    · exact ⟨_, rd (edge (hd i)), ⟨(Nat.mul_pos (by decide) hi.1).ne'⟩, fun _ => rfl,
        rd_epi _ (edge_inj (hd i)), localized_relative _ _ (g i) hi.2.1 hi.2.2⟩
    · refine ⟨n i, 1, inferInstance, fun h => (hi h).elim, by simp, ?_⟩
      rw [one_kronecker_one]
      exact localized_one _
  choose m p hm hq hpp hp using main
  refine ⟨rack m, p, ?_, hpp, hp⟩
  apply (((tendsto_nat_floor_mul_div_atTop ha.le).comp hn').const_mul (2 : ℝ)).congr'
  filter_upwards [hgood] with i hi
  rw [rack_dim, rack_dim, hq i hi, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Winding
