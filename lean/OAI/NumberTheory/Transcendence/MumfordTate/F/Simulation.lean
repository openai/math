module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Stretch
import OAI.NumberTheory.Transcendence.MumfordTate.F.Pair
import OAI.NumberTheory.Transcendence.MumfordTate.L.InstrAction
import OAI.NumberTheory.Transcendence.Shared.MatrixBlocks

/-!
# Change of jet length for measurement stations

Final synthesis of the stretch contract §F.5 to §F.9. We combine
the crystalline gauge, the sheet gauge and the algebraic
equivariance of the stations to apply the tape stretch theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open L
open scoped LaurentSeries Matrix

/-! ## Restriction to a sheet block -/

section

open Matrix (blockDiagonal)

variable {R I J : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

lemma restrict_block (U : GL (I × J) R) (i j : J)
    (h : ∀ a b, b.2 = j → U.val a b ≠ 0 → a.2 = i) :
    ∃ W : GL I R,
      (∀ a b, W.val a b = U.val (a, i) (b, j)) ∧
      (∀ a b, W⁻¹.val a b = U⁻¹.val (a, j) (b, i)) ∧
      ∀ x y : J → Matrix I I R,
        SemiconjBy U.val (blockDiagonal x) (blockDiagonal y) →
        SemiconjBy W.val (x j) (y i) := by
  let w := Matrix.of fun a b => U.val (a, i) (b, j)
  let v := Matrix.of fun a b => U⁻¹.val (a, j) (b, i)
  have hw : v * w = 1 := by
    ext a b
    have h' := Matrix.ext_iff.mpr U.inv_mul (a, j) (b, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single i] at h'
    · simpa only [Matrix.one_apply, Prod.mk.injEq, and_true] using! h'
    · intro l _ hn
      exact Finset.sum_eq_zero (fun c _ => mul_eq_zero_of_right _ <|
        by_contra (fun hne => hn (h _ _ rfl hne)))
    · simp
  refine ⟨⟨w, v, mul_eq_one_comm.mp hw, hw⟩, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro x y hxy
  ext a b
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using!
    Matrix.ext_iff.mpr hxy (a, i) (b, j)

end

open Arith.Local
open Matrix (blockDiagonal)
open HahnSeries (ofPowerSeries)

variable {p : ℕ} [Fact p.Prime]
  {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {ρ : GQ →* GL T ZHat} {n : ℕ} [NeZero n]

local notation "K" => ℂ_[p]
local notation "H" => ℂ_[p]⸨X⸩
local notation "Cst" => HahnSeries.C

lemma phi_C (x : K) : phi p (Cst x) = Cst x := LaurentSeries.expand_C ..

namespace Sim

def st (B : Block C ρ n) (κ : qbar →+* K) (u : T → ZMod n) (q : ℕ) :=
  ((B.stat u q).change κ).map (ofPowerSeries ℤ K)

lemma st_rows (B : Block C ρ n) (κ : qbar →+* K) (u : T → ZMod n) (q : ℕ) :
    (st B κ u q).rd = cuspCp p ∘ C.rd ∧
    (st B κ u q).wd = cuspCp p ∘ C.wd ∧
    ∀ r, (st B κ u q).lbl r = Cst (algebraMap ℚ K (pick q (QZ.ofZMod n r))) := by
  rw [st, Block.stat, Core.station_change]
  exact ⟨rfl, rfl, fun _ => HahnSeries.ofPowerSeries_C _⟩

variable {l : Level C ρ n}

def splitQ (s : Split l) (κ : qbar →+* K) : GL (Both T F n) H :=
  Matrix.GeneralLinearGroup.map (HahnSeries.C.comp κ) s.Q

lemma split_fixed (s : Split l) (κ : qbar →+* K) :
    (splitQ s κ).val.map (phi p) = (splitQ s κ).val :=
  Matrix.ext (fun i j => phi_C (κ (s.Q.val i j)))

lemma split_diagonal (s : Split l) (κ : qbar →+* K) (q : ℕ) (r : ZMod n) :
    SemiconjBy (splitQ s κ).val
      (blockDiagonal fun u => (st s.toBlock κ u q).D r)
      ((l.mark.D s.b r).map (cuspCp p)) := by
  let f := (ofPowerSeries ℤ K).comp (PowerSeries.map κ)
  have h := FrameGauge.mapEntries (s.split r).symm f
  have hQ : (s.Q.val.map PowerSeries.C).map f = (splitQ s κ).val := by
    refine Matrix.ext fun i j => ?_
    change ofPowerSeries _ _ (PowerSeries.map κ (PowerSeries.C _)) = Cst _
    rw [PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
  have hd : ((l.mark.D s.b r).map (PowerSeries.map (algebraMap ℚ qbar))).map f =
      (l.mark.D s.b r).map (cuspCp p) := by
    rw [Matrix.map_map]
    congr 1
    funext x
    change ofPowerSeries ℤ K (PowerSeries.map κ _) = ofPowerSeries ℤ K _
    rw [← RingHom.comp_apply (PowerSeries.map κ), ← PowerSeries.map_comp,
      Subsingleton.elim (κ.comp (algebraMap ℚ qbar)) (algebraMap ℚ K)]
  rw [hQ, hd, Matrix.blockDiagonal_map _ _ (map_zero _)] at h
  exact h

def entries (D : Polynomial K) {I : Type} (X : Matrix I I H) : Prop :=
  ∀ i j, Deep.Slope D (X i j)

lemma entries.mul {D : Polynomial K} {I : Type} [Fintype I] {X Y : Matrix I I H}
    (hx : entries D X) (hy : entries D Y) : entries D (X * Y) :=
  fun i j => Deep.Slope.sum (s := Finset.univ) (f := fun k => X i k * Y k j)
    (fun _ _ => (hx _ _).mul (hy _ _))

/-- Intertwiner from the sheets at t to the sheets at t^p. -/
structure Bridge (B : Block C ρ n) (κ : qbar →+* K) (u v : T → ZMod n) where
  W : GL (Bott F n) H
  slope : entries (C.QOver K) W.val
  slope_inv : entries (C.QOver K) W⁻¹.val
  sheets q r : SemiconjBy W.val ((st B κ v q).D r) (((st B κ u q).D r).map (phi p))

/-- Pass to the arbitrarily chosen split frame. `P` is the algebraic
change-of-basis; `U` is the whole gauge in the split frame; `v` its
column block belonging to `u`, mapping isomorphically onto the `g u`
block. -/
lemma bridge [MatricesTheorem] (s : Split l)
    (D : C.toBase.Boundary (Integers p))
    (hm : GoodModel C.toBase l.A p) {κ : qbar →+* K} {g : GQ}
    (hg : MatchesFrob κ g) (u : T → ZMod n) :
    Nonempty (Bridge s.toBlock κ u (labAct ρ g u)) := by
  obtain ⟨τ, ht, hτ⟩ := hg
  obtain ⟨w⟩ := hm.frameGauge D ht s.b.toBasis
  let P := splitQ s κ
  let U := P⁻¹ * w.mat * P
  have hU i j (hj : j.2 = u) (h : U.val i j ≠ 0) : i.2 = labAct ρ g u := by
    refine l.η_injective (κ.injective ?_)
    rw [l.η_eqv, hτ, ← hj]
    exact w.support κ s.S l.separator s.separator s.Q (fun a => l.η a.2)
      s.eigen.symm i j h
  obtain ⟨v, hv, hv', hv₀⟩ := restrict_block U _ _ hU
  have hp : entries (C.QOver K) P.val := fun i j => Deep.Slope.C (κ (s.Q.val i j))
  have hp' : entries (C.QOver K) P⁻¹.val := fun i j => Deep.Slope.C (κ (s.Q⁻¹.val i j))
  refine ⟨⟨v⁻¹, fun i j => ?_, fun i j => ?_, fun q r => ?_⟩⟩
  · rw [hv']
    have : entries (C.QOver K) U⁻¹.val := by
      unfold U
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      exact hp'.mul (entries.mul w.slope_inv hp)
    exact this _ _
  · rw [inv_inv, hv]
    exact (hp'.mul w.slope).mul hp _ _
  · apply SemiconjBy.units_inv_symm_left
    apply hv₀ (fun a => ((st s.toBlock κ a q).D r).map (phi p))
      (fun a => (st s.toBlock κ a q).D r)
    let X := (l.mark.D s.b r).map (cuspCp p)
    have hw : SemiconjBy w.mat.val (X.map (phi p)) X := by
      refine w.read (l.mark.J_idem r) ?_
      rw [← (MatricesTheorem.regular l.mark s.b).coe_D]
      exact Matrix.ext fun _ _ => (pushCup_ps _).symm
    have hs := split_diagonal s κ q r
    refine (hs.units_inv_symm_left.mul_left hw).mul_left ?_
    have h := FrameGauge.mapEntries hs (phi p).toRingHom
    rw [Matrix.blockDiagonal_map _ _ (map_zero _), AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, split_fixed] at h
    exact h

/-! ## Gauging the program -/

variable {ι : Type}

section Uniform

variable {D : Polynomial ℂ_[p]}

lemma uniform_Mv {I J : Type} [Fintype J] (m : Matrix I J H) (v : ι → J → H)
    (hm : ∀ i j, Deep.Slope D (m i j))
    (hv : ∀ j, UniformSlope D (fun x => v x j)) (i : I) :
    UniformSlope D (fun x => (m *ᵥ v x) i) :=
  UniformSlope.sum (s := Finset.univ) (f := fun j x => m i j * v x j)
    (fun j _ => (UniformSlope.const (hm i j)).mul (hv j))

omit [DecidableEq F] in
lemma uniform_pull {m : Matrix F F H} {v : ι → F → H}
    (hm : entries D m)
    (hv : ∀ j, UniformSlope D (fun x => v x j)) (d i j) :
    UniformSlope D (fun x => pull d m (v x) i j) := by
  let R := uniformSlopeAlgebra D ι
  let A : Matrix F F R := Matrix.of fun a b => ⟨_, UniformSlope.const (hm a b)⟩
  let b (j : F) : R := ⟨_, hv j⟩
  suffices (pull d A b i j).val = (fun x => pull d m (v x) i j) from
    this ▸ (pull d A b i j).property
  funext x
  let f := (Pi.evalRingHom (fun _ => H) x).comp R.val.toRingHom
  exact Matrix.ext_iff.mpr (map_pull d f A b) i j

end Uniform

open scoped Kronecker

lemma intertwine_inv {R I J I' J' : Type} [CommRing R]
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
    {X Y : Matrix (I' × J') (I × J) R}
    (S : GL I R) (S' : GL I' R)
    (h : (S'.val ⊗ₖ 1) * X = Y * (S.val ⊗ₖ 1)) :
    X * (S⁻¹.val ⊗ₖ 1) = (S'⁻¹.val ⊗ₖ 1) * Y :=
  calc
    _ = (S'⁻¹.val ⊗ₖ 1) * ((S'.val ⊗ₖ 1) * X) * (S⁻¹.val ⊗ₖ 1) := by
      rw [← Matrix.mul_assoc (S'⁻¹.val ⊗ₖ (1 : Matrix J' J' R)), ← Matrix.mul_kronecker_mul,
        Units.inv_mul, one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
    _ = _ := by
      rw [h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        Units.mul_inv, one_mul, Matrix.one_kronecker_one, Matrix.mul_one]

variable {A : GL T ℂ_[p]}
  {M : GL (F ⊕ T) ℂ_[p]⸨X⸩} {μ : ℂ_[p]}
  {B : Block C ρ n} {κ : qbar →+* ℂ_[p]} {u v : T → ZMod n}

def shift (M : GL (F ⊕ T) H) (z : T → K) :=
  M.val.toBlocks₁₂ *ᵥ (Cst ∘ z)

lemma shift_eqn (h : IsCrystalGauge C A M μ) (z : T → K) (y : F → H) :
    M.val *ᵥ Sum.elim y (Cst ∘ z) =
      Sum.elim (M.val.toBlocks₁₁ *ᵥ y + shift M z) (Cst ∘ (A.val *ᵥ z)) := by
  apply funext
  rintro (i|i)
  · exact congrFun (mulVec_comp_inl (A := M.val) _) i
  · have r := mulVec_comp_inr_of_zero h.lowerLeft (Sum.elim y (Cst ∘ z))
    rw [h.lowerRight] at r
    exact (congrFun r i).trans (RingHom.map_mulVec _ _ _ _).symm

lemma baseProgram (B : Block C ρ n) (κ : qbar →+* K) (u : T → ZMod n)
    (q : ℕ) (z : T → K) (sc : Script T F) (a : ℕ → K) (k i : ℕ) :
    (B.program κ u q z sc a k i).map (ofPowerSeries ℤ K) =
      (st B κ u q).steps (Cst ∘ z) sc (Cst ∘ a) k i := by
  simp only [Block.program, Station.program, Station.map_steps,
    st, Function.comp_def, HahnSeries.ofPowerSeries_C]

lemma oldProgram (B : Block C ρ n) (κ : qbar →+* K) (u : T → ZMod n)
    (q : ℕ) (z : T → K) (sc : Script T F) (a : ℕ → K) (k i : ℕ) :
    (B.program κ u q z sc a k i).map (fun f => phi p (f : H)) =
      ((st B κ u q).map (phi p)).steps (Cst ∘ z) sc (Cst ∘ a) k i := by
  rw [← Function.comp_def (phi p) (ofPowerSeries ℤ K), ← Matrix.map_map, baseProgram]
  rw [← AlgHom.coe_toRingHom, Station.map_steps]
  simp only [AlgHom.coe_toRingHom, Function.comp_def, phi_C]

/-- Pulling new state data back to old (bottom-state polynomials
acted on by affine substitution). -/
def state (h : IsCrystalGauge C A M μ) (b : Bridge B κ u v) (z : T → K) (k i : ℕ) :
    GL (St F (Bott F n) k i) H :=
  b.W.kronecker (pullGL (width k i) (upperGL₁₁ M h.lowerLeft) (shift M z))

lemma step (h : IsCrystalGauge C A M μ) (b : Bridge B κ u v) (z : T → K)
    (q : ℕ) (sc : Script T F) (a : ℕ → K) (k i : ℕ) :
    (B.program κ v q (A.val *ᵥ z) sc (sc.mutate μ a) k i).map (ofPowerSeries ℤ K) *
      ((state h b z k i)⁻¹.val ⊗ₖ 1) =
    ((state h b z k (i+1))⁻¹.val ⊗ₖ 1) *
      (B.program κ u q z sc a k i).map (fun f => phi p (f : H)) := by
  apply intertwine_inv
  rw [oldProgram, baseProgram, sc.map_mutate]
  obtain ⟨orow, ow, ol⟩ := st_rows B κ u q
  obtain ⟨nrow, nw, nl⟩ := st_rows B κ v q
  refine Station.steps_intertwine _ _ _ _ _ _ _ _
    M.val.toBlocks₁₁ (shift M z) _ b.W.val (fun r => b.sheets q r) ?_ ?_
  · intro r y
    rw [Station.read_instr, Station.read_instr, ← shift_eqn h,
      Matrix.dotProduct_mulVec, nrow, h.read, nl]
    simp only [Station.map, orow, Function.comp_apply, ol, phi_C]
  · simp only [Station.map, ow, nw, h.write]
    funext j
    exact Algebra.smul_def μ (cuspCp p (C.wd j))

/-- Thus pushing is a stretch gauge, also in families: the affine shift
depends on the de Rham parameter `z`, so take it bounded to ensure
uniform slope bounds. There is no problem with scaling the writer
parameters `a` since the gauge is independent of them. -/
lemma stretchGauge (h : IsCrystalGauge C A M μ) (b : Bridge B κ u v)
    (q : ℕ) (sc : Script T F) (k : ℕ)
    (z : ι → T → K) (a : ι → ℕ → K)
    {r : ℝ} (hz : ∀ x, ‖z x‖ ≤ r) :
    StretchGauge sc.len (C.QOver K)
      (fun x => B.program κ u q (z x) sc (a x) k)
      (fun x => B.program κ v q (A.val *ᵥ z x) sc (sc.mutate μ (a x)) k) := by
  let D := C.QOver K
  have hs (i) : UniformSlope D (fun x => shift M (z x) i) :=
    uniform_Mv _ (fun x => Cst ∘ z x)
      (fun _ _ => h.slope _ _) (fun j =>
        UniformSlope.C (fun x => (norm_le_pi_norm (z x) j).trans (hz x))) i
  have ht : entries D M⁻¹.val.toBlocks₁₁ := fun _ _ => h.slope_inv _ _
  have hs' (i) : UniformSlope D (fun x => (-(M⁻¹.val.toBlocks₁₁ *ᵥ shift M (z x))) i) :=
    (uniform_Mv _ _ ht hs i).neg
  refine ⟨fun x i => (state h b (z x) k i)⁻¹,
    ⟨fun i _ r s => ?_, fun i _ r s => ?_, fun x i _ => step h b (z x) q sc (a x) k i⟩⟩
  · exact (UniformSlope.const (b.slope_inv r.1 s.1)).mul
      (uniform_pull ht hs' _ r.2 s.2)
  · exact (UniformSlope.const (b.slope r.1 s.1)).mul
      (uniform_pull (m := M.val.toBlocks₁₁) (fun _ _ => h.slope _ _) hs _ r.2 s.2)

/-! ## Iterating the tape stretching theorem -/

open Filter
open scoped Matrix.Norms.Operator

theorem stretches [StretchTheorem] (h : IsCrystalGauge C A M μ) {g : GQ}
    (hb : ∀ u, Nonempty (Bridge B κ u (labAct ρ g u))) :
    Stretches B κ A g := by
  intro q sc k ℓ V hV δ hδ
  refine ⟨sc.mutate (μ ^ ℓ), fun R => eventually_all.mpr (fun u => ?_)⟩
  let X := {x : (T → K) × (ℕ → K) // ‖x.1‖ ≤ R ∧ ∀ i, ‖x.2 i‖ ≤ R}
  let lab (c : ℕ) := labAct ρ (g ^ c) u
  let z (c : ℕ) (x : X) := (A ^ c).val *ᵥ x.val.1
  let a (c : ℕ) (x : X) := sc.mutate (μ ^ c) x.val.2
  let P (c : ℕ) (x : X) := B.program κ (lab c) q (z c x) sc (a c x) k
  have hz (c) (x : X) : ‖z c x‖ ≤ ‖(A ^ c).val‖ * R :=
    (Matrix.linfty_opNorm_mulVec ..).trans
      (mul_le_mul_of_nonneg_left x.property.1 (norm_nonneg _))
  have ha (c) (x : X) (i) : ‖a c x i‖ ≤ max 1 ‖μ ^ c‖ * R :=
    (sc.norm_mutate ..).trans
      (mul_le_mul_of_nonneg_left (x.property.2 i) (le_max_of_le_left zero_le_one))
  have gauge (c) : StretchGauge sc.len (C.QOver K) (P c) (P (c+1)) := by
    obtain ⟨b⟩ := hb (lab c)
    have hP : P (c+1) = fun x => B.program κ (labAct ρ g (lab c)) q
        (A.val *ᵥ z c x) sc (sc.mutate μ (a c x)) k := by
      funext x
      simp only [P, lab, z, a, pow_succ', labAct_mul, Units.val_mul,
        Matrix.mulVec_mulVec, sc.mutate_mutate]
    rw [hP]
    exact stretchGauge h b q sc k _ _ (hz c)
  refine (StretchTheorem.run sc.len ℓ _ P (norm_coeff_Q_le_one C.toBase p)
    (by rw [Base.coeff_zero_QOver, norm_one]) ?_ (fun c _ => gauge c) V hV δ hδ).mono ?_
  · intro c _ i hi _ _
    obtain ⟨d, hd⟩ := B.program_bounded κ q sc k
      (max (‖(A^c).val‖ * R) (max 1 ‖μ ^ c‖ * R))
    exact ⟨d, fun x n => hd (lab c) _ _ ((hz c x).trans (le_max_left ..))
      (fun j => (ha c x j).trans (le_max_right ..)) i hi n _ _⟩
  · intro m hm z₀ a₀ hz₀ ha₀ t t' ht
    let x : X := ⟨(z₀, a₀), hz₀, ha₀⟩
    have hp : P 0 x = B.program κ u q z₀ sc a₀ k := by
      simp [P, lab, z, a, x, labAct_one]
    specialize hm x t t' ht
    rw [hp, Base.natDegree_QOver] at hm
    exact hm

end Sim

public theorem Stretch.assemblyStep [MatricesTheorem] [StretchTheorem] : Stretch := by
  constructor
  intro T F _ _ _ _ C
  filter_upwards [C.toBase.eventually_boundary] with p hp _ κ A g hA hg ρ n _ l hm s
  obtain ⟨D⟩ := hp
  obtain ⟨_, _, h⟩ := hA
  exact Sim.stretches h (Sim.bridge s D hm hg)

end OAI.NumberTheory.Transcendence.MumfordTate.F
