module

public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.World
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Drive
public import OAI.NumberTheory.Transcendence.Drive.Operations
import OAI.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof
import OAI.NumberTheory.Transcendence.Mobile.Carry
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span
import OAI.NumberTheory.Transcendence.MatrixApprox.Det
import Mathlib.Tactic.IrreducibleDef

/-!
# From path-drive gates to period rigidity

We build worlds on the contragredient affine representation (the polynomial
space): the two vertices are identical, comparisons and Galois action induced
by linear transformations. A translation followed by the constant-term
reading allows polynomial evaluation; this supplies enough probes by elementary
interpolation. A single gate for a moderate-complexity representation supplies
all the move matrices, simultaneously at two localization scales.

Combining with the world laws gives both rigidity in the label game and
measures (amplified case).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)

namespace Engine

/-! ## Scalar bookkeeping -/

@[expose] public section

/-- Localization budget (ordinary). -/
irreducible_def small (s : ℕ) : ℕ := 2^(s^120)

/-- Localization budget (amplified). We can re-use it for complexity. -/
irreducible_def large (s : ℕ) : ℕ := 2^(s^11000)

/-- Jet length. -/
irreducible_def jets (s : ℕ) (B : ℝ) : ℕ :=
  ⌈precision s * B / exp ((s:ℝ)^100)⌉₊

def cost (ι : Type) [Fintype ι] (d : ℕ) (H : ℝ) : ℝ :=
  d * (card ι + H)

def regCost (ι : Type) [Fintype ι] (c : Config) (H : ℝ) : ℝ :=
  cost (ι ⊕ ι ⊕ ι) (c.D ι) H

def actionCost (ι : Type) [Fintype ι] (s : ℕ) : ℝ :=
  (s:ℝ) + s + log (card ι) + s + log (card ι)

/-- Bounds used in the drive-to-world construction. `c` is the drive cost
constant; `C` the original comparison log bound. -/
structure Bounds (ι : Type) [Fintype ι] (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) : Prop where
  n_ge : 2 ≤ level s p
  lo_ge : 2 ≤ small s
  lo_ge' : d ≤ small s
  hi_ge : small s ≤ large s
  comparison : cost ι d C ≤ s
  probe : cost ι d d ≤ s
  reads_inv : card (Mon ι d) * (log (card (Mon ι d)) + cost ι d d) ≤ s
  degree : (cfg s p B).D (Mon ι d) * d ≤ large s
  complexity : regCost (Mon ι d) (cfg s p B) (cost ι d 0) ≤ large s
  jets_ge : B ≤ jets s B
  jets_poly : (level s p * large s * large s)^c ≤ jets s B
  aux : ((level s p : ℝ) * large s)^c * jets s B ≤ exp (overhead s B)
  h_ge : (cfg s p B).goodPrec ≤ hcap s B
  height : (c:ℝ) * jets s B * log ((level s p : ℝ) * large s * large s) ≤ hcap s B
  good : (cfg s p B).goodPrec ≤ jets s B
  action : regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) + 1 ≤ ampU s B
  rank : (small s : ℝ)⁻¹ ≤ (cfg s p B).rankRatio
  lo_frame : cost ι d (c * log (small s)) ≤ (cfg s p B).frameBound
  lo_loc : (cfg s p B).stepPrec (hcap s B) ≤ (small s : ℝ) * jets s B
  hi_frame : cost ι d (c * log (large s)) ≤ ampFrame s
  hi_loc : (alphabet s : ℝ)^100 * ampU s B ≤ (large s : ℝ) * jets s B

def EngineScales : Prop :=
  ∀ (ι : Type) [Fintype ι] (C c S : ℕ),
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s → S ≤ s ∧
      ∀ p : Nat.Primes, p.val ≤ s → ∀ B : ℝ, 1 ≤ B → Bounds ι C c d s p B

end

/-! ## Representation costs -/

variable {ι : Type} [Fintype ι] {d : ℕ} {H : ℝ}

lemma cost_nonneg (h : 0 ≤ H) : 0 ≤ cost ι d H := by
  unfold cost
  positivity

lemma card_le_cost (h : 0 ≤ H) :
    (card (Mon ι d) : ℝ) ≤ exp (cost ι d H) := by
  have h' : (d + 1 : ℝ) ^ card ι ≤ exp ((card ι : ℝ)*d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  refine le_trans (by exact_mod_cast Mon.card_le ι d) (h'.trans (Real.exp_le_exp.mpr ?_))
  unfold cost
  rw [mul_comm]
  gcongr
  exact le_add_of_nonneg_right h

lemma le_cost :
    ((card ι + 1) * exp H)^d ≤ exp (cost ι d H) := by
  rw [cost, Real.exp_nat_mul, Real.exp_add]
  gcongr
  exact Real.add_one_le_exp _

variable [DecidableEq ι]

lemma rep_bound {R : Type} [SeminormedCommRing R] [NormOneClass R] {g : AGL ι R}
    (h : 0 ≤ H) (hg : ∀ j, ‖g.coord j‖ ≤ exp H) :
    GLBound (cost ι d H) (rep d g) := by
  constructor <;> intro i j
  · rw [val_rep]
    exact (AGL.norm_sym_inv_le (Real.one_le_exp h) hg j i).trans le_cost
  · rw [← map_inv, val_rep, inv_inv]
    exact (AGL.norm_sym_le (Real.one_le_exp h) hg j i).trans le_cost

lemma shift_bound {x : ι → ℤ} (hx : ∀ i, (x i).natAbs ≤ d) :
    GLBound (cost ι d d) (rep d (AGL.shift x)) := by
  have h (i) : ‖x i‖ ≤ exp d := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact (Nat.cast_le.mpr (hx i)).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  apply rep_bound (by positivity)
  rintro (⟨i, j⟩ | ⟨i, j⟩ | ⟨i⟩ | ⟨i⟩)
  · by_cases hij : i = j <;> simp [AGL.coord, one_apply, hij, Real.exp_nonneg]
  · by_cases hij : i = j <;> simp [AGL.coord, one_apply, hij, Real.exp_nonneg]
  · exact h _
  · simpa [AGL.coord, ← AGL.shift_neg] using h i

section
variable {c : Config}

omit [Fintype ι] in
lemma blocks {R : Type} [CommRing R] (P : R → Prop) (p0 : P 0) (p1 : P 1)
    {M : Matrix ι ι R} (hM : ∀ i j, P (M i j)) :
    ∀ i j : ι ⊕ ι ⊕ ι, P (fromBlocks M 0 0 1 i j)
  | .inl i, .inl j => hM i j
  | .inl _, .inr _ => p0
  | .inr _, .inl _ => p0
  | .inr i, .inr j => by
    by_cases h : i = j
    · simpa [h] using p1
    · simpa [one_apply, h] using p0

lemma reg_bound {R : Type} [SeminormedCommRing R] [NormOneClass R]
    {M : Matrix ι ι R} (h : 0 ≤ H) (hM : MatSmall H M) :
    MatSmall (regCost ι c H) (registerMat c M) := by
  have h0 : ‖(0:R)‖ ≤ exp H := by rw [norm_zero]; positivity
  have h1 : ‖(1:R)‖ ≤ exp H := by rw [norm_one]; exact Real.one_le_exp h
  intro i j
  refine le_trans ?_ le_cost
  apply norm_affMat_le (Real.one_le_exp h) _ (fun _ => h0)
  exact blocks (fun x => ‖x‖ ≤ exp H) h0 h1 hM

lemma reg_degree {σ : Type} {k : ℕ} {M : Matrix ι ι (MvPolynomial σ ℤ)}
    (hM : ∀ i j, (M i j).totalDegree ≤ k) (i j) :
    (registerMat c M i j).totalDegree ≤ c.D ι * k :=
  totalDegree_affMat_le
    (blocks (fun p : MvPolynomial σ ℤ => p.totalDegree ≤ k) (by simp) (by simp) hM)
    (by simp) i j

lemma map_reg {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix ι ι R) :
    (registerMat c M).map φ = registerMat c (M.map φ) := by
  simp [registerMat, map_affMat_linear, fromBlocks_map]

def request (d : ℕ) (c : Config) :
    AGL ι ℂ →* Matrix (Joint (Mon ι d) c) (Joint (Mon ι d) c) ℂ where
  toFun g := registerMat c (rep d g).val
  map_one' := by simp [registerMat, fromBlocks_one]
  map_mul' g h := by simp [registerMat, ← affMat_mul_linear, fromBlocks_multiply]

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma request_small {A : ℕ} (hd : c.D (Mon ι d) * d ≤ A)
    (h : regCost (Mon ι d) c (cost ι d 0) ≤ A) : SmallRep A (request (ι := ι) d c) := by
  have h0 : 0 ≤ cost ι d 0 := cost_nonneg le_rfl
  have h' := Real.exp_le_exp.mpr h
  refine ⟨(card_le_cost h0).trans h', ?_⟩
  intro i j
  refine ⟨registerMat c (AGL.symInvPoly ι d)ᵀ i j, ?_, ?_, ?_⟩
  · refine (reg_degree ?_ i j).trans hd
    exact fun i j => AGL.totalDegree_symInvPoly_le j i
  · rw [← MvPolynomial.norm_eq_sum]
    refine (reg_bound h0 ?_ i j).trans h'
    intro i j
    refine (AGL.norm_symInvPoly_le j i).trans ?_
    simpa only [Real.exp_zero, mul_one] using le_cost (ι := ι) (d := d) (H := 0)
  · intro g
    change ((registerMat c (AGL.symInvPoly ι d)ᵀ).map
      (MvPolynomial.aeval g.coord).toRingHom) i j = registerMat c (rep d g).val i j
    rw [map_reg, transpose_map, val_rep]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AGL.map_symInvPoly]

end

/-! ## Spanning probes by evaluating on a grid -/

def paths (x : Mon ι d → ι → ℤ) (a : Mon ι d) : GL (Mon ι d) ℤ :=
  rep d (AGL.shift (x a))

lemma exists_probes :
    ∃ x : Mon ι d → ι → ℤ, (∀ a i, (x a i).natAbs ≤ d) ∧
      IsUnit (reads 0 (paths x)).det := by
  let G : Finset ℂ := (Finset.range (d+1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hd (i : ι) : MvPolynomial.degreeOf i (1 : MvPolynomial ι ℂ) + d < G.card := by
    simp [G]
  obtain ⟨y, hy, b, hb⟩ := exists_basis_evalVec
    (span_evalVec_grid {y : ι → ℂ | ∀ i, y i ∈ G} (fun _ => G) 1 one_ne_zero hd
      (fun _ h _ => h))
  have h (a : Mon ι d) (i : ι) : ∃ z : ℤ, z.natAbs ≤ d ∧ (z:ℂ) = y a i := by
    obtain ⟨m, hm, e⟩ := Finset.mem_map.mp (hy a i)
    refine ⟨m, ?_, ?_⟩
    · simpa using hm
    · simpa using e
  choose z hz ez using h
  refine ⟨fun a => -(z a), ?_, ?_⟩
  · simpa using hz
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
  convert b.linearIndependent using 1
  ext a i
  change Int.castRingHom ℂ ((rep d (AGL.shift (-z a))).val 0 i) = b a i
  rw [hb, rep_shift_read, map_evalVec]
  simp [ez]

lemma reads_inverse {T : ι → GL ι ℤ} {r : ι}
    (h : 0 ≤ H) (hT : ∀ a, GLBound H (T a)) (hu : IsUnit (reads r T).det) :
    MatSmall (card ι * (log (card ι) + H)) (reads r T)⁻¹ := by
  have hm : MatSmall H (reads r T) := fun a i => (hT a).complex.mat r i
  have hd : exp (-0) ≤ ‖(reads r T).det‖ := by
    let det := (Matrix.of (fun a i => (T a).val r i)).det
    have e : (det : ℂ) = (reads r T).det :=
      (Int.castRingHom ℂ).map_det _
    have hne : det ≠ 0 := by
      intro h
      rw [h, Int.cast_zero] at e
      exact hu.ne_zero e.symm
    rw [← e, neg_zero, Real.exp_zero, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  simpa only [zero_add] using hm.inv h hd

/-! ## Building the world -/

variable {K : IntermediateField ℚ ℂ}

/-- Gates and probes for a specific choice of parameters. -/
structure Kit (V : Vertex K ι) (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) where
  bounds : Bounds ι C c d s p B
  comparison : GLBound s (lin d V.P)
  x : Mon ι d → ι → ℤ
  hx : ∀ a i, (x a i).natAbs ≤ d
  unit : IsUnit (reads 0 (paths x)).det
  D : Deck K ι (level s p)
  good : D.Good V c (large s)
  gate : Gate V D (request d (cfg s p B)) 1 c (large s) (large s) (jets s B)

variable {V : Vertex K ι} {C c s : ℕ} {p : Nat.Primes} {B : ℝ}

namespace Kit
variable (t : Kit V C c d s p B)

local notation "b" => Mon ι d
local notation "q" => cfg s p B
local notation "m" => jets s B

abbrev Aux := t.D.H × Fin m

def y (v : Bool) (a : b) : ι → ℤ :=
  if v then -t.x a else t.x a

lemma y_bound (v a i) : (t.y v a i).natAbs ≤ d := by
  cases v <;> simpa [y] using t.hx a i

def cube (v : Bool) (a : b) : Cube ι (large s) :=
  ⟨t.y v a, fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans t.bounds.hi_ge⟩

def w : World b q t.Aux where
  P _ := lin d V.P
  r := 0
  handle _ i := rep d (t.D.frame i.1)
  Param := Unit
  move v a := (t.gate.mat (t.cube v a)).map MvPolynomial.C
  H := hcap s B

lemma atPlace {R : Type} [CommRing R] (σ : qbar →+* R) (u v a) :
    t.w.atPlace σ u v a = (t.gate.mat (t.cube v a)).map σ := by
  ext i j
  exact MvPolynomial.eval₂Hom_C σ u _

lemma valid : t.w.Valid where
  P_bound _ := t.comparison
  reader := lin_reader d V.P
  H_ge := t.bounds.h_ge
  height := by
    apply Charge.of_tuple _ (t.gate.height.trans t.bounds.height)
    intro v h _ hv u _ v' a
    rw [t.atPlace]
    exact fun i j => hv (t.cube v' a, i, j)

lemma card_le : (card t.Aux : ℝ) ≤ exp (overhead s B) := by
  simp only [Aux, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  refine le_trans ?_ t.bounds.aux
  gcongr
  exact_mod_cast t.good.card

lemma remarks (σ : GK K) :
    t.w.Remarks σ (lin d (V.galMod (level s p) σ)) := by
  let g := V.galMod (level s p) σ
  let π : Equiv.Perm t.Aux := (t.D.gal σ).prodCongr (Equiv.refl _)
  have hh (v i) : t.w.handle v (π i) * 1 = lin d g * t.w.handle v i := by
    rw [mul_one]
    change rep d (t.D.frame (t.D.gal σ i.1)) =
      rep d (AGL.linear g) * rep d (t.D.frame i.1)
    rw [t.good.frame_gal, map_mul]
  refine ⟨fun _ => π, ⟨lin d g, 1, hh _, hh _, lin_reader d g⟩, ?_⟩
  intro u hu
  refine ⟨u, hu, fun v a => ?_⟩
  rw [atPlace, atPlace]
  ext i j
  exact congrArg refHom (t.gate.invariant (t.cube v a) σ
    i.1.1 i.1.2 i.2 j.1.1 j.1.2 j.2)

lemma action (v) (g : AGL ι ℤ) :
    request d q (V.dR g) =
      registerMat q (t.w.action v (rep d g)).val := by
  refine congrArg (fun a : GL b ℂ => registerMat q a.val)
    (show rep d (V.dR g) = t.w.action v (rep d g) from ?_)
  have e : V.dR g =
      AGL.linear V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear V.P)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, ← map_rep]
  rfl

def T (v : Bool) (a : b) := rep d (AGL.shift (t.y v a))

def perm (v : Bool) (a : b) : Equiv.Perm t.Aux :=
  (t.D.move (t.y v a)).prodCongr (Equiv.refl _)

lemma T_true (a) : t.T true a = (t.T false a)⁻¹ := by
  simp [T, y, AGL.shift_neg]

lemma perm_true (a) : t.perm true a = (t.perm false a).symm := by
  have h0 := t.good.move_add 0 0
  rw [add_zero] at h0
  have h0' : t.D.move 0 = 1 := mul_left_cancel (h0.symm.trans (mul_one _).symm)
  have h : t.D.move (t.y true a) = (t.D.move (t.y false a))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← t.good.move_add]
    simpa [y] using h0'
  unfold perm
  rw [h]
  rfl

lemma T_bound (v a) : GLBound s (t.T v a) :=
  (shift_bound (t.y_bound v a)).mono t.bounds.probe

lemma handle (v a i) :
    t.w.handle (!v) (t.perm v a i) = glCast _ (t.T v a) * t.w.handle v i := by
  change rep d (t.D.frame (t.D.move (t.y v a) i.1)) =
    glCast _ (rep d (AGL.shift (t.y v a))) * rep d (t.D.frame i.1)
  rw [t.good.frame_move, map_mul, glCast, map_rep, AGL.map_shift]
  rfl

lemma ref (u v a) :
    MatSmall (-(m : ℝ)) (t.w.atPlace refHom u v a - t.w.ideal v (t.T v a) (t.perm v a)) := by
  have e : t.D.ideal V (request d q) m (t.y v a) =
      t.w.ideal v (t.T v a) (t.perm v a) := by
    ext ⟨⟨i,r⟩,i'⟩ ⟨⟨j,r'⟩,j'⟩
    simp [Deck.ideal, World.ideal, perm, t.action v, T]
  rw [← e, t.atPlace]
  simpa only [Nat.cast_one, one_mul] using! t.gate.ref (t.cube v a)

lemma goodAt (u) : t.w.GoodAt u := by
  have rk : 0 ≤ (q).moveRank b t.Aux := by
    unfold Config.moveRank Config.rankRatio
    positivity
  have near := fun v a => (t.ref u v a).near.mono rk (neg_le_neg t.bounds.good)
  refine ⟨t.T false, t.perm false, t.T_bound false, ?_, t.handle false, near false, ?_⟩
  · have hT (a) : GLBound (cost ι d d) (paths t.x a) := shift_bound (t.hx a)
    have h0 : 0 ≤ cost ι d d := cost_nonneg (by positivity)
    exact ⟨_, (reads_inverse h0 hT t.unit).mono t.bounds.reads_inv, nonsing_inv_mul _ t.unit⟩
  · intro a
    rw [← t.T_true, ← t.perm_true]
    exact near true a

lemma smallAt (u v a) :
    MatSmall (ampU s B) (t.w.atPlace refHom u v a) := by
  have ha : GLBound (actionCost b s) (t.w.action v (t.T v a)) :=
    (t.comparison.mul (t.T_bound v a).complex).mul t.comparison.inv
  have ha0 : 0 ≤ actionCost b s := by
    have hl : 0 ≤ log (card b) := Real.log_natCast_nonneg _
    unfold actionCost
    positivity
  have hi : MatSmall (regCost b q (actionCost b s)) (t.w.ideal v (t.T v a) (t.perm v a)) := by
    intro i j
    simp only [World.ideal, of_apply]
    split
    · exact reg_bound ha0 ha.mat _ _
    · rw [norm_zero]
      positivity
  have h := (t.ref u v a).add hi
  rw [sub_add_cancel, max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg _))
    (show 0 ≤ regCost b q (actionCost b s) from cost_nonneg ha0))] at h
  exact h.mono t.bounds.action

/-! ### Localization -/

def frames (R : ℕ) (_v : Bool) (i : t.Aux) : GL b ℤ := rep d (t.D.tile R i.1)

lemma frames_handle {R : ℕ} (v : Bool) (i j : t.Aux)
    (h : t.D.center R i.1 = t.D.center R j.1) :
    glCast _ (t.frames R (!v) i * (t.frames R v j)⁻¹) =
      t.w.handle (!v) i * (t.w.handle v j)⁻¹ := by
  unfold frames glCast
  rw [map_mul, map_inv, map_rep, map_rep]
  change _ = rep d (t.D.frame i.1) * (rep d (t.D.frame j.1))⁻¹
  unfold Deck.center at h
  rw [inv_mul_eq_iff_eq_mul] at h
  rw [h, map_mul, map_mul, map_inv, mul_assoc, mul_inv_cancel_right]

lemma localAt {R : ℕ} (hl : small s ≤ R) (hu : R ≤ large s) {F P : ℝ}
    (hf : cost ι d (c * log R) ≤ F) (hp : P ≤ (R:ℝ)*m) (u) : t.w.LocalAt u F P := by
  have hrs : 0 < (small s : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) t.bounds.lo_ge
  have hr := t.bounds.lo_ge.trans hl
  have hl' : (small s : ℝ) ≤ R := by exact_mod_cast hl
  refine ⟨t.frames R, ?_, ?_⟩
  · intro v i
    have hh : 0 ≤ (c:ℝ)*log R :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    refine (rep_bound hh ?_).mono hf
    intro j
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
      Real.exp_nat_mul, Real.exp_log (hrs.trans_le hl')]
    exact_mod_cast t.good.small hr hu _ _
  intro v a
  obtain ⟨M, hm, near⟩ := t.gate.loc (t.cube v a) hr hu
    (fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans hl)
  choose z hz he using hm
  let U : Matrix t.Aux t.Aux ℂ := .of fun i j => z i.1 i.2 j.1 j.2
  refine ⟨U, fun i j h => t.frames_handle v i j (hz i.1 i.2 j.1 j.2 h), ?_⟩
  have e : M = t.w.fromFrames v (t.frames R) U := by
    ext ⟨⟨i,r⟩,i'⟩ ⟨⟨j,r'⟩,j'⟩
    rw [he, t.action v, map_mul, map_inv]
    rfl
  rw [← e, t.atPlace]
  refine near.mono ?_ (neg_le_neg hp)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_anti₀ hrs hl').trans t.bounds.rank) (by positivity)

lemma inputs : WorldInputs t.w ((lin d).comp (V.galMod (level s p))) where
  card_le := t.card_le
  valid := t.valid
  capped := le_rfl
  localizes u _ := t.localAt le_rfl t.bounds.hi_ge t.bounds.lo_frame t.bounds.lo_loc u
  remarks := t.remarks

lemma goodAmp : t.w.GoodAmp (ampFrame s) (ampU s B) :=
  ⟨0, t.goodAt 0, t.smallAt 0,
    t.localAt t.bounds.hi_ge le_rfl t.bounds.hi_frame t.bounds.hi_loc 0⟩

end Kit

/-! ## Consequences -/

/-- A matrix pair supported by a good world. -/
def Supported (s : ℕ) (p : Nat.Primes) (B : ℝ) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (w : World ι (cfg s p B) J), w.P false = P ∧ WorldInputs w gal ∧
      w.GoodAmp (ampFrame s) (ampU s B)

lemma Kit.supported (t : Kit V C c d s p B) (hb : 1 ≤ B) :
    Supported s p B (lin d V.P) ((lin d).comp (V.galMod (level s p))) := by
  have hm : 1 ≤ jets s B := by exact_mod_cast hb.trans t.bounds.jets_ge
  have : NeZero (jets s B) := ⟨Nat.ne_of_gt hm⟩
  exact ⟨t.Aux, inferInstance, inferInstance, inferInstance, t.w, rfl, t.inputs, t.goodAmp⟩

variable {Q : Prop}

/-- Package the uniformity. -/
def Supply (Q : Prop) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧ ∀ B ≥ B₀, Supported s p B P gal

lemma supply_lin (sc : EngineScales) (hv : V.Ready Q) (p : Nat.Primes) (S : ℕ) :
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s →
      S ≤ s ∧ p.val ≤ s ∧ Supply Q (lin d V.P) ((lin d).comp (V.galMod (level s p))) := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ j, ‖(AGL.linear V.P).coord j‖ ≤ exp C := by
    obtain ⟨b, hb⟩ := (Set.finite_range (fun j => ‖(AGL.linear V.P).coord j‖)).bddAbove
    refine ⟨⌈log b⌉₊, fun j => ?_⟩
    exact (hb (Set.mem_range_self j)).trans (Real.le_exp_of_log_le (Nat.le_ceil _))
  obtain ⟨c, _, decks⟩ := hv 1
  obtain ⟨k, hk⟩ := sc ι C c (max S p.val)
  refine ⟨k, fun d s hs => ?_⟩
  obtain ⟨hs, bd⟩ := hk d s hs
  obtain ⟨hs, hp⟩ := max_le_iff.mp hs
  have h₀ := bd p hp 1 le_rfl
  have hi := h₀.lo_ge.trans h₀.hi_ge
  obtain ⟨D, hD⟩ := decks h₀.n_ge hi
  refine ⟨hs, hp, max 1 D.threshold, le_max_left _ _, ?_, ?_⟩
  · intro hQ
    simp [hD.quant hQ]
  intro B hb
  obtain ⟨hb, ht⟩ := max_le_iff.mp hb
  have h := bd p hp B hb
  have ht' : D.threshold ≤ jets s B := by exact_mod_cast ht.trans h.jets_ge
  obtain ⟨g⟩ := hD.gate hi h.jets_poly ht' (request_small h.degree h.complexity)
  obtain ⟨x, hx, hu⟩ := exists_probes (ι := ι) (d := d)
  have cmp := (rep_bound (Nat.cast_nonneg _) hC).mono h.comparison
  exact Kit.supported ⟨h, cmp, x, hx, hu, D, hD.toGood, g⟩ hb

lemma supply_rho [Closure] (sc : EngineScales) (hv : V.Ready Q) (p : Nat.Primes) (S : ℕ) :
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s →
      S ≤ s ∧ p.val ≤ s ∧ Supply Q (rho d V.P) ((rho d).comp (V.galMod (level s p))) := by
  obtain ⟨k, hk⟩ := supply_lin sc (hv.copies ι) p S
  refine ⟨k, fun d s hs => ?_⟩
  have e : (rho d).comp (V.galMod (level s p)) =
      (lin d).comp ((V.copies ι).galMod (level s p)) := by
    refine MonoidHom.ext (fun σ => ?_)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Vertex.copies_galMod]
    rfl
  rw [e]
  exact hk d s hs

lemma continuous_rho (hv : Continuous V.gal) (d s : ℕ) (p : Nat.Primes) :
    Continuous ((rho d).comp (V.galMod (level s p))) :=
  Continuous.comp (g := rho d) continuous_of_discreteTopology (V.continuous_galMod hv _)

end Engine

open Engine

public theorem DRigid.assemblyStep [Closure] (sc : EngineScales)
    (law : WorldLaw) (control : ControlLaw) : DRigid := by
  intro K _ ι _ _ V hv hc d p
  obtain ⟨k, hk⟩ := supply_rho sc hv p 0
  unfold WorldLaw at law
  unfold ControlLaw at control
  filter_upwards [eventually_ge_atTop ((d+2)^k), law, control] with s hs hw hctrl
  obtain ⟨_, _, B₀, _, _, sup⟩ := hk d s hs
  filter_upwards [eventually_ge_atTop B₀] with B hB
  obtain ⟨J, _, _, _, w, e, input, u, good, _⟩ := sup B hB
  apply hctrl _ _ _ _ _ (continuous_rho hc d s p)
  rw [← e]
  apply hw _ _ _ _ _ _ _ input
  obtain ⟨T, π, h⟩ := good
  exact ⟨T, π, u, h⟩

public theorem DAmp.assemblyStep [Closure] (sc : EngineScales)
    (law : AmpLaw) : DAmp := by
  obtain ⟨S, hl⟩ := eventually_atTop.mp law
  intro K _ ι _ _ V Q hv hc
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨k, hk⟩ := supply_rho sc hv p S
  refine ⟨k, fun d s hs => ?_⟩
  obtain ⟨hs, hp, B₀, h₀, hQ, sup⟩ := hk d s hs
  refine ⟨B₀, h₀, hQ, ?_⟩
  intro B hB L _ hL
  apply lower_of_ne
  intro B' hB'
  obtain ⟨J, _, _, _, w, e, input, good⟩ := sup B' (hB.trans hB')
  rw [← e]
  let inc := Subgroup.inclusion (GK_antitone hL)
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  exact hl s hs p B' L _ _ w (((rho d).comp (V.galMod (level s p))).comp inc)
    hp ((continuous_rho hc d s p).comp hinc)
    { input with remarks := fun σ => input.remarks (inc σ) } good

end OAI.NumberTheory.Transcendence.LoopD
