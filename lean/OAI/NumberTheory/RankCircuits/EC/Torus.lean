module
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Universal archimedean point group and grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Function

/-- Universal cover. -/
def Z := ℝ × ℝ

namespace Z

instance : NormedAddCommGroup Z := inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
instance : NormedSpace ℝ Z := inferInstanceAs (NormedSpace ℝ (ℝ × ℝ))
instance : NormedSpace ℚ Z := inferInstanceAs (NormedSpace ℚ (ℝ × ℝ))
instance : IsAddTorsionFree Z := inferInstanceAs (IsAddTorsionFree (ℝ × ℝ))
instance : Infinite Z := inferInstanceAs (Infinite (ℝ × ℝ))
instance : ProperSpace Z := inferInstanceAs (ProperSpace (ℝ × ℝ))

def coord : Z ≃ₗᵢ[ℝ] ℝ × ℝ :=
  LinearIsometryEquiv.refl _ _

def mk (u v : ℝ) : Z := (u, v)

def u : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap

def v : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coord.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma u_mk (a b : ℝ) : u (mk a b) = a := rfl
@[simp] lemma v_mk (a b : ℝ) : v (mk a b) = b := rfl
@[simp] lemma mk_eta (z : Z) : mk (u z) (v z) = z := rfl
@[simp] lemma mk_zero : mk 0 0 = 0 := rfl

@[ext] lemma ext {x y : Z} (hu : u x = u y) (hv : v x = v y) : x = y :=
  Prod.ext hu hv

lemma norm_def (z : Z) : ‖z‖ = max ‖u z‖ ‖v z‖ := rfl

/-- Division on cover. -/
def frac (n : ℕ) : Z →+ Z where
  toFun z := (n : ℚ)⁻¹ • z
  map_zero' := smul_zero _
  map_add' := smul_add _

@[simp] lemma nsmul_frac (n : ℕ) [NeZero n] (z) : n • frac n z = z := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) z

@[simp] lemma frac_nsmul (n : ℕ) [NeZero n] (z) : frac n (n • z) = z := by
  rw [map_nsmul, nsmul_frac]

lemma frac_mul (n m : ℕ) (z) : frac (n*m) z = frac n (frac m z) := by
  change ((n*m : ℕ) : ℚ)⁻¹ • z = (n : ℚ)⁻¹ • (m : ℚ)⁻¹ • z
  rw [Nat.cast_mul, mul_inv, mul_smul]

end Z

/-- Complex points. -/
def Pt := UnitAddCircle × UnitAddCircle

instance : NormedAddCommGroup Pt :=
  inferInstanceAs (NormedAddCommGroup (UnitAddCircle × UnitAddCircle))

namespace Pt

def coord : Pt ≃+ UnitAddCircle × UnitAddCircle :=
  AddEquiv.refl _

instance : CompactSpace Pt := inferInstanceAs (CompactSpace (UnitAddCircle × UnitAddCircle))
instance : ConnectedSpace Pt := inferInstanceAs (ConnectedSpace (UnitAddCircle × UnitAddCircle))
instance : DivisibleBy Pt ℤ := inferInstanceAs (DivisibleBy (UnitAddCircle × UnitAddCircle) ℤ)

lemma norm_coord (x : Pt) : ‖coord x‖ = ‖x‖ := rfl

lemma norm_le (x : Pt) : ‖x‖ ≤ 1 / 2 := by
  have hh (a : UnitAddCircle) : ‖a‖ ≤ 1 / 2 := by
    simpa only [abs_one] using AddCircle.norm_le_half_period (x := a) 1 one_ne_zero
  rw [← norm_coord, Prod.norm_def]
  exact max_le (hh _) (hh _)

end Pt

/-- Cover projection. -/
def pr : Z →+ Pt :=
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  Pt.coord.symm.toAddMonoidHom.comp (q.prodMap q)

lemma coord_pr (z : Z) : Pt.coord (pr z) = (↑(Z.u z), ↑(Z.v z)) := rfl

lemma norm_pr {z : Z} (hz : ‖z‖ ≤ 1 / 2) : ‖pr z‖ = ‖z‖ := by
  rw [Z.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz
  rw [← Pt.norm_coord, coord_pr, Prod.norm_def, Z.norm_def]
  simp only [Real.norm_eq_abs]
  congr 1
  · exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rw [abs_one]; exact hz.1)
  · exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by rw [abs_one]; exact hz.2)

lemma norm_pr_le (z : Z) : ‖pr z‖ ≤ ‖z‖ :=
  (le_total ‖z‖ _).elim (fun h ↦ (norm_pr h).le) ((pr z).norm_le.trans)

lemma continuous_pr : Continuous pr :=
  AddMonoidHomClass.continuous_of_bound pr 1 fun z ↦ by rw [one_mul]; exact norm_pr_le z

lemma pr_eq_zero_iff (z : Z) :
    pr z = 0 ↔ ∃ i j : ℤ, z = Z.mk i j := by
  rw [← Pt.coord.injective.eq_iff, coord_pr, map_zero, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨i, h⟩, ⟨j, e⟩⟩
    exact ⟨i, j, Z.ext h.symm e.symm⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩

lemma half_lt_norm {z : Z} (hz : pr z = 0) (hne : z ≠ 0) : 1 / 2 < ‖z‖ :=
  lt_of_not_ge fun h ↦ hne <| norm_eq_zero.mp <| by rw [← norm_pr h, hz, norm_zero]

/-- Lifting to a shortest vector. -/
def Pt.up (x : Pt) : Z :=
  let f := AddCircle.equivIco (1 : ℝ) (- (1 / 2))
  Z.mk (f (Pt.coord x).1) (f (Pt.coord x).2)

@[simp]
lemma pr_up (x : Pt) : pr x.up = x :=
  Pt.coord.injective (Prod.ext AddCircle.coe_equivIco AddCircle.coe_equivIco)

lemma pr_surjective : Surjective pr := fun x ↦ ⟨_, pr_up x⟩

@[simp]
lemma Pt.norm_up (x : Pt) : ‖x.up‖ = ‖x‖ := by
  have hf (y : UnitAddCircle) :
      ‖((AddCircle.equivIco (1 : ℝ) (- (1 / 2)) y).val)‖ ≤ 1 / 2 := by
    let u := AddCircle.equivIco (1 : ℝ) (- (1 / 2)) y
    exact abs_le.mpr ⟨u.property.1, u.property.2.le.trans (by norm_num)⟩
  have hu : ‖x.up‖ ≤ 1 / 2 := by
    rw [Z.norm_def]
    exact max_le (hf _) (hf _)
  rw [← norm_pr hu, pr_up]

@[simp]
lemma Pt.up_zero : (0 : Pt).up = 0 := by rw [← norm_eq_zero, norm_up, norm_zero]

lemma isOpenMap_pr : IsOpenMap pr :=
  let hc : IsOpenMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  hc.prodMap hc

lemma isQuotientMap_pr : Topology.IsQuotientMap pr :=
  isOpenMap_pr.isQuotientMap continuous_pr pr_surjective

instance : DivisibleBy Pt ℕ := AddGroup.divisibleByNatOfDivisibleByInt Pt

/-- n-torsion grid. -/
def grid (n : ℕ) : AddSubgroup Pt := (nsmulAddMonoidHom n).ker

/-- n-torsion grid. -/
abbrev Grid (n : ℕ) := ↥(grid n)

variable {n m : ℕ}

lemma mem_grid {x : Pt} : x ∈ grid n ↔ n • x = 0 := Iff.rfl

lemma grid_mono (h : n ∣ m) : grid n ≤ grid m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  rw [mem_grid, mul_comm, mul_smul, mem_grid.mp hx, smul_zero]

lemma one_le_norm {z : Z} (hz : pr z = 0) (hne : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨i, j, rfl⟩ := (pr_eq_zero_iff z).mp hz
  rw [Z.norm_def, le_max_iff, Z.u_mk, Z.v_mk]
  simp only [Real.norm_eq_abs]
  rcases ne_or_eq i 0 with hi|rfl
  · left; exact_mod_cast (Int.one_le_abs hi)
  · right
    have hj : j ≠ 0 := by rintro rfl; exact hne (by simp)
    exact_mod_cast (Int.one_le_abs hj)

lemma norm_grid [NeZero n] {x : Pt} (hx : x ∈ grid n) (hne : x ≠ 0) :
    1 ≤ n * ‖x‖ := by
  have h : n • x.up ≠ 0 := by
    apply smul_ne_zero (NeZero.ne n)
    rwa [← norm_pos_iff, Pt.norm_up, norm_pos_iff]
  rw [← Pt.norm_up, ← Real.norm_natCast, ← norm_smul, Nat.cast_smul_eq_nsmul]
  exact one_le_norm (by rw [map_nsmul, pr_up]; exact hx) h

namespace Grid

def inc (h : n ∣ m) : Grid n →+ Grid m := AddSubgroup.inclusion (grid_mono h)

@[simp]
lemma coe_inc (h : n ∣ m) (x : Grid n) : (inc h x : Pt) = x := rfl

lemma val_killed (x : Grid n) : n • (x : Pt) = 0 := x.property

lemma killed (x : Grid n) : n • x = 0 := Subtype.ext x.val_killed

variable [NeZero n]

def pair : ZMod n × ZMod n →+ Grid n :=
  let q : ZMod n × ZMod n →+ Pt :=
    Pt.coord.symm.toAddMonoidHom.comp (ZMod.toAddCircle.prodMap ZMod.toAddCircle)
  q.codRestrict (grid n) fun (x, y) ↦ by
    rw [mem_grid, ← map_nsmul, Prod.smul_mk]
    have hh (z : ZMod n) : n • z = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [hh, hh]
    exact map_zero q

lemma coord_pair (x : ZMod n × ZMod n) :
    Pt.coord (pair x) = (ZMod.toAddCircle x.1, ZMod.toAddCircle x.2) := rfl

lemma pair_intCast (i j : ℤ) :
    (pair ((i : ZMod n), j) : Pt) = pr (Z.mk (i / (n : ℝ)) (j / (n : ℝ))) := by
  apply Pt.coord.injective
  rw [coord_pair, coord_pr, Z.u_mk, Z.v_mk]
  simp only [ZMod.toAddCircle_intCast]

lemma pair_bijective : Bijective (pair (n := n)) := by
  constructor
  · intro x y h
    replace h := congrArg (fun z : Grid n ↦ Pt.coord z) h
    simp only [coord_pair, Prod.mk.injEq, (ZMod.toAddCircle_injective n).eq_iff] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := pr_surjective x
    rw [mem_grid, ← map_nsmul, pr_eq_zero_iff] at hx
    obtain ⟨i, j, h⟩ := hx
    refine ⟨(i,j), Subtype.ext ?_⟩
    rw [pair_intCast]
    change _ = pr z
    apply congrArg pr
    rw [← smul_right_inj (NeZero.ne n), h]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    ext <;> simp <;> field_simp

/-- Canonical identification with pairs modulo n. -/
def ofPair : ZMod n × ZMod n ≃+ Grid n := AddEquiv.ofBijective pair pair_bijective

instance : Fintype (Grid n) := Fintype.ofEquiv _ ofPair.toEquiv

lemma card : Fintype.card (Grid n) = n ^ 2 := by
  rw [← Fintype.card_congr (ofPair (n := n)).toEquiv, Fintype.card_prod, ZMod.card, sq]

end Grid

lemma period (i j : ℤ) : pr (Z.mk i j) = 0 :=
  (pr_eq_zero_iff _).mpr ⟨_, _, rfl⟩

lemma exists_order (n : ℕ) (hn : 0 < n) : ∃ x : Pt, addOrderOf x = n := by
  refine ⟨Pt.coord.symm (↑((1 : ℝ) / n),0), ?_⟩
  rw [AddEquiv.addOrderOf_eq, Prod.addOrderOf_mk, AddCircle.addOrderOf_period_div hn,
    addOrderOf_zero, Nat.lcm_one_right]

instance : Infinite Pt := by
  choose f hf using fun n : ℕ ↦ exists_order (n+1) (Nat.succ_pos _)
  refine Infinite.of_injective f fun {a b} h ↦ ?_
  exact Nat.succ.inj ((hf a).symm.trans (h ▸ hf b))

end OAI.NumberTheory.RankCircuits.EC
