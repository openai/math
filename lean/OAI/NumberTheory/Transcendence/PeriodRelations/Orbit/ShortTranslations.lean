module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.PathBounds
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Basic
import OAI.NumberTheory.Transcendence.Shared.AGL.Tile

/-!
# Short reader translates

For antenna monodromy, reader translates using loops with few
straight segments already span, with an index bound uniform
in fixed format. This adapts One/L/Stage, using Walk instead of
paths with clearance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

open Matrix Curves Jet FiniteMeasurement Module Path.Homotopic.Quotient

private lemma span_walk {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {A : Finset ℂ} {x : U A}
    (v : πpath x x → V) (T : πpath x x → V →ₗ[k] V)
    (h : ∀ p q, v (p.trans q) = T q (v p)) :
    Submodule.span k (v '' {p | Walk (5 * finrank k V) p}) =
      Submodule.span k (Set.range v) := by
  let L (n : ℕ) := Submodule.span k (v '' {p | Walk (5 * n) p})
  have hm : Monotone L := fun _ _ hle =>
    Submodule.span_mono (Set.image_mono fun _ hp => Walk.mono hp (by omega))
  obtain ⟨n, hn, he⟩ : ∃ n ≤ finrank k V, L (n+1) ≤ L n := by
    by_contra! hh
    have hg (i : ℕ) (hi : i ≤ finrank k V + 1) : i ≤ finrank k (L i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        exact lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (hm (Nat.le_succ i)) (hh i (by omega))))
    exact (Nat.lt_succ_self _).not_ge ((hg _ le_rfl).trans (Submodule.finrank_le _))
  have hf (q) (hq : Walk 5 q) : L n ≤ (L n).comap (T q) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    change T q (v p) ∈ L n
    rw [← h]
    exact he (Submodule.subset_span ⟨_, (Walk.trans hp hq).mono (by omega), rfl⟩)

  have hv : Submodule.span k (Set.range v) ≤ L n := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨_, hp⟩ := exists_walk p
    refine Walk.recLoop x (fun _ p => v p ∈ L n) ?_ ?_ hp
    · exact Submodule.subset_span ⟨_, Walk.refl.mono (Nat.zero_le _), rfl⟩
    rintro _ p q hp hq
    rw [h]
    exact hf q hq hp
  exact le_antisymm (Submodule.span_mono (Set.image_subset_range ..)) (hv.trans (hm hn))

variable {b h : ℕ} {K : IntermediateField ℚ ℂ}
variable (D : FiniteMeasurement K b h)

/-- Rows read by transport around a chosen loop then calling
at cusp (in cusp branch from anchor). -/
def probe (p : D.Loop) : Ind b h → ℤ := D.r ᵥ* (D.μ p).val

def cap (b h : ℕ) := 5 * (h+b)

lemma μ_symm (p : D.Loop) : D.μ p.symm = (D.μ p)⁻¹ := by
  apply mul_left_cancel (a := D.μ p)
  rw [← D.μ_trans, Path.Homotopic.Quotient.symm_trans, D.μ_refl, mul_inv_cancel]

lemma probe_span :
    Submodule.span ℚ ((fun p => (Int.cast : ℤ → ℚ) ∘ probe D p) '' {p | Walk (cap b h) p}) =
      ⊤ := by
  let f := Int.castRingHom ℚ
  let v (p : D.Loop) := f ∘ (D.r ᵥ* (D.μ p)⁻¹.val)
  have hv : ∀ p q, v (p.trans q) = vecMulLinear ((D.μ q)⁻¹.val.map f) (v p) := by
    intro p q
    funext i
    dsimp only [v, Function.comp, vecMulLinear_apply]
    rw [D.μ_trans, _root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul]
    exact f.map_vecMul ..
  have cap_eq : cap b h = 5 * finrank ℚ (Ind b h → ℚ) := by simp [cap, Ind]
  apply top_unique
  rw [← D.r_span, cap_eq]
  refine le_trans (Submodule.span_mono (t := Set.range v) ?_) ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.symm, by unfold v; rw [μ_symm, inv_inv]; rfl⟩
  rw [← span_walk v _ hv]
  apply Submodule.span_mono
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.symm, Walk.symm hp, by dsimp only [probe]; rw [μ_symm]; rfl⟩

abbrev readMat (p : Ind b h → D.Loop) : Matrix (Ind b h) (Ind b h) ℤ :=
  .of fun i => probe D (p i)

/-- Short loop basis; using μ rather than its inverse. -/
theorem exists_routes :
    ∃ p : Ind b h → D.Loop, (∀ i, Walk (cap b h) (p i)) ∧ (readMat D p).det ≠ 0 := by
  let c₀ := Basis.ofSpan (probe_span D).ge
  let c := c₀.reindex (c₀.indexEquiv (Pi.basisFun ℚ (Ind b h)))
  have he (i) : c i ∈ (fun p => (Int.cast : ℤ → ℚ) ∘ probe D p) '' {p | Walk (cap b h) p} :=
    Basis.ofSpan_subset (probe_span D).ge ⟨_, (c₀.reindex_apply _ i).symm⟩
  choose p hp he using he
  refine ⟨p, hp, fun hf => ?_⟩
  have he' : ((readMat D p).map (fun x => (x : ℚ))).row = c :=
    funext he
  have hdet : IsUnit ((readMat D p).map (fun x => (x : ℚ))).det := by
    rw [← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit, he']
    exact c.linearIndependent
  rw [← Int.cast_det, hf, Int.cast_zero] at hdet
  exact hdet.ne_zero rfl

def RowBox {ι : Type*} (x : ι → ℤ) (M : ℕ) : Prop :=
  ∀ i, (x i).natAbs ≤ M

def Box {ι κ : Type*} (P : Matrix ι κ ℤ) (M : ℕ) : Prop :=
  ∀ i j, (P i j).natAbs ≤ M

section Box
variable {ι κ τ : Type*} {M N : ℕ}

lemma RowBox.dot [Fintype ι] {x y : ι → ℤ} (hx : RowBox x M) (hy : RowBox y N) :
    (x ⬝ᵥ y).natAbs ≤ Fintype.card ι * (M * N) := by
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
  simpa only [Int.natAbs_mul] using Nat.mul_le_mul (hx i) (hy i)

lemma Box.mul [Fintype κ] {P : Matrix ι κ ℤ} {Q : Matrix κ τ ℤ}
    (hp : Box P M) (hq : Box Q N) :
    Box (P * Q) (Fintype.card κ * (M * N)) :=
  fun i j => RowBox.dot (hp i) (fun k => hq k j)

lemma RowBox.vecMul [Fintype ι] {x : ι → ℤ} {P : Matrix ι κ ℤ}
    (hx : RowBox x M) (hp : Box P N) :
    RowBox (x ᵥ* P) (Fintype.card ι * (M * N)) :=
  fun j => RowBox.dot hx (fun i => hp i j)

lemma Box.one [DecidableEq ι] : Box (1 : Matrix ι ι ℤ) 1 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> decide

lemma RowBox.mono {x : ι → ℤ} (hx : RowBox x M) (hle : M ≤ N) : RowBox x N :=
  fun i => (hx i).trans hle

lemma Box.mono {P : Matrix ι κ ℤ} (hp : Box P M) (hle : M ≤ N) : Box P N :=
  fun i => RowBox.mono (hp i) hle

lemma Box.det [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℤ}
    (hp : Box P M) :
    P.det.natAbs ≤ (Fintype.card ι).factorial * M ^ Fintype.card ι :=
  int_natAbs_det_bound _ hp

end Box

/-- Bounds independent of bit-size. -/
structure RouteBound (M : ℕ) : Prop where
  reader : RowBox D.r M
  writer : Box D.B M
  loops {p} : Walk 5 p → Box (D.μ p).val M

namespace RouteBound

variable {D} {M : ℕ} (hD : RouteBound D M)
include hD

lemma μ {n p} (hp : Walk n p) :
    Box (D.μ p).val (((h+b)*M)^n) := by
  refine Walk.recLoop D.anchor (fun n p => Box (D.μ p).val (((h+b)*M)^n))
    ?_ ?_ hp
  · rw [D.μ_refl, pow_zero]
    exact Box.one
  · intro n p q hp hq
    rw [D.μ_trans, Units.val_mul, pow_succ', mul_assoc]
    simpa only [Ind, Fintype.card_sum, Fintype.card_fin]
      using (hD.loops hq).mul hp

lemma μ_inv {n p} (hp : Walk n p) :
    Box (D.μ p)⁻¹.val (((h+b)*M)^n) := by
  rw [← μ_symm]
  exact hD.μ hp.symm

lemma probe {n p} (hp : Walk n p) :
    RowBox (probe D p) (((h+b)*M)^(n+1)) := by
  rw [pow_succ', mul_assoc]
  simpa only [Orbit.probe, Ind, Fintype.card_sum, Fintype.card_fin]
    using hD.reader.vecMul (hD.μ hp)

lemma readMat {n} {p : Ind b h → D.Loop} (hp : ∀ i, Walk n (p i)) :
    Box (readMat D p) (((h+b)*M)^(n+1)) :=
  fun _ => hD.probe (hp _)

end RouteBound

def readCap (b h M : ℕ) :=
  (h+b).factorial * ((((h+b)*M)^(cap b h+1))^(h+b))

/-- Fixed denominator clearing reader probes. -/
def readDen (b h M : ℕ) := (readCap b h M).factorial

lemma readDen_pos (b h M : ℕ) : 0 < readDen b h M :=
  Nat.factorial_pos _

variable {D} {M : ℕ}

lemma det_dvd_readDen (hD : RouteBound D M) {p : Ind b h → D.Loop}
    (hp : ∀ i, Walk (cap b h) (p i)) (hd : (readMat D p).det ≠ 0) :
    (readMat D p).det ∣ (readDen b h M : ℤ) := by
  have hle : (readMat D p).det.natAbs ≤ readCap b h M := by
    simpa only [readCap, Ind, Fintype.card_sum, Fintype.card_fin]
      using (hD.readMat hp).det
  exact Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr
    (Nat.dvd_factorial (Int.natAbs_pos.mpr hd) hle))

/-- Matrix left-combination of short reader rows. -/
lemma readDen_combination (hD : RouteBound D M) :
    ∃ (p : Ind b h → D.Loop) (A : Matrix (Ind b h) (Ind b h) ℤ),
      (∀ i, Walk (cap b h) (p i)) ∧
      A * readMat D p = (readDen b h M : ℤ) • 1 := by
  obtain ⟨p,hp,hd⟩ := exists_routes D
  obtain ⟨a, ha⟩ := det_dvd_readDen hD hp hd
  refine ⟨p, a • (readMat D p).adjugate, hp, ?_⟩
  rw [smul_mul_assoc, adjugate_mul, smul_smul, ha, mul_comm a]
end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit
