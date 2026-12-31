module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play.Through
import OAI.Combinatorics.Langlands.CyclicWalkGap
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Fee accounting on rational grids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open Digit
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p
variable {V : Type*} [AddCommGroup V] [Module (AinfC p) V]
local notation "Lat" => Submodule R V
variable {ι : Type*}
local notation "All" => Submodule R (ι → V)
open Submodule

/-- Bill in log units. -/
def bill (B : ι → Lat) (M : All) (q : ι → ℚ) :=
  boxOut p (columns B) (M ⊔ noise B q)

variable {B : ι → Submodule (AinfC p) V}
variable {M N K : Submodule (AinfC p) (ι → V)}
variable {q d : ι → ℚ}

theorem bill_zero (B : ι → Lat) (M : All) : bill B M 0 = 0 := by
  rw [bill, noise_zero]
  exact boxOut_zero le_sup_right

theorem bill_add (B : ι → Lat) (M : All) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    bill B M (q+d) = bill B M q + bill B (slide B q M) d := by
  have eq : noise B q ⊔ (M ⊔ noise B (q+d)) = M ⊔ noise B q := by
    rw [sup_left_comm, sup_eq_left.mpr (noise_anti B (le_add_of_nonneg_right hd))]
  unfold bill
  rw [boxOut_split (noise_le B q) _, eq]
  congr 1
  rw [← slide_sup B q M (noise_le B d), slide, boxOut_inf_right, noise_add B hq hd, noise_eq B q, boxOut_map]

theorem OK.bill_map [Fintype ι] [DecidableEq ι] [Module ℚ V]
    {i j : ι} {a : ℚ} (ok : OK B i j a) (tie : q i = q j) (M : All) :
    bill B (M.map (shear i j a)) q = bill B M q := by
  unfold bill
  conv_lhs =>
    rw [← ok.preserve tie, ← ok.ambient, ← Submodule.map_sup, boxOut_map,
      comap_map_eq_of_injective ok.bij.injective]

variable [DecidableEq ι]

/-- Spot bill reads a projection. -/
theorem bill_spot (le : K ≤ columns B) (j : ι) (t : ℚ) :
    bill B K (Pi.single j t) =
      boxOut p (B j) (K.map (LinearMap.proj j) ⊔ sink t (B j)) := by
  have eq : columns B ⊓
      (K.map (LinearMap.proj j) ⊔ sink t (B j)).comap (LinearMap.proj j) =
      K ⊔ noise B (Pi.single j t) := by
    have ne : columns B ⊓ (sink t (B j)).comap (LinearMap.proj j) =
        noise B (Pi.single j t) := by
      apply le_antisymm
      · rintro x ⟨hx, xj⟩
        rw [noise, mem_columns]
        intro k
        by_cases kj : k = j
        · subst k; rw [Pi.single_eq_same]; exact xj
        rw [Pi.single_eq_of_ne kj, sink_zero]
        exact mem_columns.mp hx k
      · refine le_inf (noise_le ..) ?_
        intro x hx
        have e := mem_columns.mp hx j
        rw [Pi.single_eq_same] at e
        exact e
    rw [sup_comm, comap_sup_map, ← inf_sup_assoc_of_le _ le, ne, sup_comm]
  rw [bill, ← eq, boxOut_inf_right, ← boxOut_map, proj_columns]

/-- If the new helper profile covers the projected column with
defect, the bill includes the whole defect once heating goes deep
enough. -/
private theorem billed {U H L : Lat} {r : ℝ}
    (rail : Rail U H r) (le : L ≤ H)
    {t : ℚ} (hot : sink t H ≤ L) :
    boxOut p U (L ⊔ sink t U) =
      boxOut p U (H ⊔ sink t U) + boxOut p H L := by
  have w : H ⊓ sink t U ≤ L := by
    rintro x ⟨hx,sx⟩
    obtain ⟨y,hy,rfl⟩ := mem_sink.mp sx
    exact hot (mem_sink.mpr ⟨_,rail.clear _ hy hx,rfl⟩)
  rw [boxOut_split rail.le _, ← sup_assoc, sup_eq_left.mpr le]
  congr 1
  rw [← boxOut_inf_right, sup_comm, ← inf_sup_assoc_of_le _ le, sup_eq_right.mpr w]

open Filter Topology

variable {s : ℝ} {g : Grid p s} {x y : ι → Tile p V}

/-- Finite and convergent bill on a grid. Cost expressed in temperature
units, so multiplying bill by `s`. -/
structure Settled (g : Grid p s) (B : ι → Lat) (M : All)
    (x : ι → Tile p V) (c : ℝ) : Prop where
  fin : ∀ᶠ n in atTop, bill B M (g.depths x n) ≠ ∞
  tends : Tendsto (fun n ↦ s * (bill B M (g.depths x n)).toReal) atTop (𝓝 c)

omit [DecidableEq ι] in
theorem Settled.congr {c : ℝ} (hx : Settled g B M x c)
    (eq : ∀ n, bill B N (g.depths y n) = bill B M (g.depths x n)) :
    Settled g B N y c := by
  constructor
  · simp only [eq]
    exact hx.fin
  · simp only [eq]
    exact hx.tends

omit [DecidableEq ι] in
theorem Settled.start (hz : ∀ i, (x i).t = 0) : Settled g B M x 0 := by
  have dz : ∀ n, g.depths x n = 0 :=
    fun n ↦ funext fun i ↦ (congrArg (g.val n) (hz i)).trans (g.zero n)
  constructor
  · simp [dz, bill_zero]
  · simp only [dz, bill_zero, ENNReal.toReal_zero, mul_zero]
    exact tendsto_const_nhds

/-- Redeem the billing certificate at a row of known defect. -/
theorem Stamp.charge {j : ι} {δ c r loss : ℝ}
    (stamp : Stamp g B x y j δ M K)
    (hx : Settled g B M x c)
    (nn : ∀ i, 0 ≤ (x i).t)
    (le : K ≤ columns B)
    {H L : Lat}
    (proj : K.map (LinearMap.proj j) = L)
    (rail : Rail (B j) H r)
    (incl : L ≤ H)
    (fin : boxOut p H L ≠ ∞)
    (gap : boxGap p H L = loss)
    (cover : L = H ∨ (s * loss < δ ∧
      ∀ t : ℚ, loss < t * logP p → sink t H ≤ L)) :
    Settled g B M y (c + (δ * r + s * loss)) := by
  obtain ⟨t,tn,lim,step,ev⟩ := stamp
  have hot : ∀ᶠ n in atTop, sink (t n) H ≤ L := by
    rcases cover with rfl|⟨lo,back⟩
    · exact .of_forall fun _ ↦ sink_le ..
    filter_upwards [lim.eventually (lt_mem_nhds lo)] with n hn
    exact back _ ((mul_lt_mul_iff_right₀ g.pos).mp hn)
  have parts : ∀ᶠ n in atTop, bill B M (g.depths y n) ≠ ∞ ∧
      s * (bill B M (g.depths y n)).toReal =
        s * (bill B M (g.depths x n)).toReal + (temp p s (t n) * r + s * loss) := by
    filter_upwards [ev,hot,hx.fin] with n e heat finite
    have split : bill B (slide B (g.depths x n) M) (Pi.single j (t n)) =
        bill B K (Pi.single j (t n)) :=
      congrArg (boxOut p (columns B)) e
    rw [step, bill_add B M (g.nn nn n) (spot_nonneg _ (tn n)),
      split, bill_spot le, proj, billed rail incl heat]
    have finite' := ENNReal.add_ne_top.mpr ⟨rail.finite (t n),fin⟩
    constructor
    · exact ENNReal.add_ne_top.mpr ⟨finite,finite'⟩
    · rw [ENNReal.toReal_add finite finite', ENNReal.toReal_add (rail.finite _) fin,
        ← boxGap, ← boxGap, rail.gap (tn n), gap]
      unfold temp
      ring
  constructor
  · exact parts.mono fun _ h ↦ h.1
  · exact (hx.tends.add ((lim.mul_const r).add_const (s * loss))).congr'
      (parts.mono fun _ h ↦ h.2.symm)

variable [Fintype ι] [Module ℚ V]

private theorem OK.settled_map {i j : ι} {a : ℚ} (ok : OK B i j a) {c : ℝ}
    (tie : (x i).t = (x j).t)
    (hx : Settled g B M x c) :
    Settled g B (M.map (shear i j a)) x c :=
  hx.congr fun n ↦ ok.bill_map (congrArg (g.val n) tie) _

/-- Simultaneous induction, carrying through-profiles and bill. -/
theorem sound {P : Matrix ι ι ℚ} {a c : ℝ} (h : Play s B x y P c)
    (hx : Through g B M x)
    (pay : Settled g B M x a) :
    Through g B (M.map (rows R P)) y ∧ Settled g B (M.map (rows R P)) y (a + c) := by
  induction h generalizing M a with
  | weaken h =>
      rw [rows_one, Submodule.map_id, add_zero]
      refine ⟨hx.weaken h,pay.congr fun n ↦ ?_⟩
      rw [g.eq (fun i ↦ (h i).temp)]
  | @heat x y j r δ h same =>
      rw [rows_one, Submodule.map_id]
      obtain ⟨hy,stamp⟩ := hx.heat h same
      have zero := boxOut_zero (le_refl (x j).L)
      refine ⟨hy, ?_⟩
      have result := stamp.charge pay hx.nn (columns_mono hx.le)
        (proj_columns j _) h.rail le_rfl (by rw [zero]; exact ENNReal.zero_ne_top)
        (loss := 0) (by rw [boxGap, zero, ENNReal.toReal_zero]) (.inl rfl)
      simpa only [mul_zero,add_zero] using result
  | @move x y i j t _ _ _ ne h same =>
      obtain ⟨hy,stamp⟩ := hx.move ne h same
      have ok : OK B i j t := ⟨ne,h.cmp.map⟩
      have le : (profile x).map (shear i j t) ≤ columns B :=
        (Submodule.map_mono (columns_mono hx.le)).trans_eq ok.ambient
      exact ⟨hy, stamp.charge (ok.settled_map h.tie pay) hx.nn le (proj_sheared ne t _)
        h.cmp.rail h.cmp.contain h.cmp.finite h.cmp.gap
        (.inr ⟨h.hot,fun _ ht ↦ h.cmp.cover ht⟩)⟩
  | @drop x y i j t ne h same =>
      rw [add_zero]
      obtain ⟨hy,eq⟩ := hx.drop ne h same
      have ok : OK B i j t := ⟨ne,h.map⟩
      exact ⟨hy, (ok.settled_map h.tie pay).congr (fun n ↦ by rw [eq]; rfl)⟩
  | trans _ _ ih jh =>
      obtain ⟨hy,p⟩ := ih hx pay
      rw [← add_assoc, rows_mul, Submodule.map_comp]
      exact jh hy p

omit [DecidableEq ι] [Fintype ι] [Module ℚ V] in
theorem settle_all (hs : 0 < s) {c : ℝ} (h : ∀ g : Grid p s, Settled g B M x c) :
    columnFee s B M (fun i ↦ (x i).t) = c := by
  obtain ⟨lo,l⟩ := Grid.exists_lower (p := p) hs
  obtain ⟨hi,r⟩ := Grid.exists_upper (p := p) hs
  let cut := columns (fun i ↦ floorLat ((x i).t / s) (B i))
  let fee := boxOut p (columns B) (M ⊔ cut)
  have low (n) : bill B M (lo.depths x n) ≤ fee := by
    apply boxOut_mono le_rfl
    refine sup_le_sup_left (columns_mono fun i ↦ ?_) _
    refine iSup₂_le fun q hq ↦ sink_anti ?_ _
    apply (temp_strictMono (p := p) hs).le_iff_le.mp
    exact (l n _).trans ((div_le_iff₀' hs).mp hq)
  have high (n) : fee ≤ bill B M (hi.depths x n) := by
    apply boxOut_mono le_rfl
    refine sup_le_sup_left (columns_mono fun i ↦ ?_) _
    exact le_iSup₂_of_le _ ((div_le_iff₀' hs).mpr (r n (x i).t)) le_rfl
  change s * fee.toReal = c
  apply le_antisymm
  · apply ge_of_tendsto (h hi).tends
    filter_upwards [(h hi).fin] with n f
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono f (high n)) hs.le
  · apply le_of_tendsto (h lo).tends
    filter_upwards [(h hi).fin] with n f
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (ne_top_of_le_ne_top f (high n)) (low n)) hs.le

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

theorem playAPI : PlayAPI where
  fee h hs hz le := by
    apply Play.settle_all hs
    intro g
    simpa only [zero_add, Play.profile] using
      (h.sound (g := g) (Play.Through.start le hz) (Play.Settled.start hz)).2

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
