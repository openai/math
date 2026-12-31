module

public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Elevate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HarborKite

/-!
# Budgeting the peak height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space GD
namespace Rise

variable {l : ℕ} {f : Fan S} {K : f.Glider}

private lemma scale (f : Fan S) (j : S.Panel) :
    (f.speed j)⁻¹ / ((f.w.D / f.w.b j : ℕ) : ℝ) = f.unitSlope := by
  -- Compare Eagle.PennantProof.speed_mul_slope.
  rw [Nat.cast_div (f.w.dvd j) (by exact_mod_cast (f.w.pos j).ne')]
  change ((f.w.b j : ℝ) / f.W)⁻¹ / _ = (f.W : ℝ) / f.w.D
  rw [inv_div, div_div_div_comm, div_self (by exact_mod_cast (f.w.pos j).ne'), div_one]

private lemma speed_pos (f : Fan S) (j) : 0 < f.speed j :=
  div_pos (show (0:ℝ) < f.w.b j by exact_mod_cast f.w.pos j) f.W_pos

variable (hl : (1 : ℕ∞) ≤ l)

local notation "U" => S.forgetMap hl

/-- Linear horizontal budget at height `l`. -/
def purse (K : f.Glider) : (S.Panel → ℝ) →ₗ[ℝ] (K.sky U).gd.lineR :=
  (linePull (K.sky U).map).comp ((linePull U).comp S.widthPrice)

lemma horiz (root : S.Rooted l) {w} (hw : S.ValidWidth w) :
    purse hl K w ∈ (K.sky U).gd.weak :=
  GD.weak_pull _ (GD.positive_weak (root.positive hl hw))

lemma funded (root : S.Rooted l) {w} (hw : S.ValidWidth w) (j)
    (gap : 2 ≤ f.speed j * S.widthGap w j) :
    ((EQC.pull (K.one U)).obj (S.activePane j).dst.eqc).Funds R.p
      (purse hl K ((1/2 : ℝ) • w)) (f.speed j)⁻¹ := by
  have g : (f.speed j)⁻¹ ≤ S.widthGap ((1/2 : ℝ) • w) j := by
    rw [Shape.widthGap_smul, ← one_div]
    exact (div_le_iff₀ (speed_pos f j)).mpr (by linarith)
  exact ((root.widthFunds hl (hw.smul (by norm_num)) j _).pull (K.sky U).map).smaller g


lemma boost [ChartedAPI R.k] (law : CotangentSlopeLaw) (root : S.Rooted l)
    (base : (S.gd l).TileBase) (valid : K.Valid) (kite : K.Kite)
    {w} (hw : S.ValidWidth w) (gap : ∀ j, 2 ≤ f.speed j * S.widthGap w j) :
    purse hl K w + K.tip U ∈ (K.sky U).gd.weak := by
  obtain ⟨m, e⟩ := kite.perfect l hl
  obtain ⟨u, c, hc, cover⟩ := kite.coords U
  rw [K.tip_eq, GD.mem_weak_iff]
  intro x
  rcases cover x with hx|⟨j, hx⟩
  · have h : purse hl K w ∈ (K.sky U).gd.weakAt x :=
      GD.mem_weak_iff.mp (horiz hl root hw) x
    exact ((K.sky U).gd.weakAt x).add_mem h
      (((K.sky U).gd.weakAt x).smul_mem f.unitSlope_pos.le (unit_weak u hx))
  · have t := law.everywhere j (valid.tile U root.tiled base).2 (K.one U)
      ((EQC.pull _).mapIso (S.windroseIso j)) (c j)
      (Nat.div_pos (Nat.le_of_dvd f.w.posD (f.w.dvd j)) (f.w.pos j)) (hc j) (inv_nonneg.mpr (speed_pos f j).le)
      (funded hl root hw j (gap j)) hx
    rwa [← map_add, ← add_smul, add_halves, one_smul, scale] at t

lemma arr {O : Layer S} (Y : Special O) (h : (l : ℕ∞) ≤ O.level) :
    (Y.lowMap h).arr ≫ (U).arr = (Y.lowMap (hl.trans h)).arr := by
  refine (congrArg GD.Map.arr
    ((Y.equivariant_low h).gd_trans (S.equivariant_forget hl))).symm.trans ?_
  apply Reframe.Equivariant.gd_congr
  ext _ x : 2
  exact S.forget_forget ..

variable [ChartedAPI R.k]

include hl in
lemma lift (law : CotangentSlopeLaw) (root : S.Rooted l)
    (base : (S.gd l).TileBase) (valid : K.Valid) (kite : K.Kite)
    {A : Ordnance S} (X : A.PeakBody f) (d : X.Dorsal) (h : (l : ℕ∞) ≤ X.O.level) :
    X.Lift := by
  have e := arr hl X.farm.special h
  obtain ⟨V, hv, hv'⟩ := valid.lift_self U X d _ e
  have a : ((V.trans (K.sky U).map).trans U).arr = X.one.arr :=
    (congrArg (· ≫ (U).arr) hv).trans e
  have p w : X.farm.hrz w = linePull V (purse hl K w) := by
    rw [X.farm.hrz_eq X.level]
    change linePull X.one (S.widthPrice w) = _
    rw [← linePull_eq_of_arr _ _ a, linePull_trans, linePull_trans]
    rfl
  constructor
  · intro w hw
    rw [p]
    exact weak_pull V (horiz hl root hw)
  · intro w hw gap
    rw [p, ←hv', ←map_add]
    exact weak_pull V (boost hl law root base valid kite hw gap)

open Filter in
lemma riseHeightAPI (S : Shape R) [KiteAPI S]
    (base : ∀ l : ℕ, 0 < l → (S.gd l).TileBase)
    (law : CotangentSlopeLaw) (arbor : ArborLaw) : RiseHeightAPI S where
  high _ := by
    obtain ⟨l, h, root⟩ := ((eventually_gt_atTop 0).and (arbor S)).exists
    have hl : (1:ℕ∞) ≤ l := by exact_mod_cast h
    refine ⟨l, ?_⟩
    intro A f le X d
    obtain ⟨K, valid, kite⟩ := KiteAPI.kite f
    exact lift hl law root (base l h) valid kite X d (by exact_mod_cast le.trans X.high)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rise
