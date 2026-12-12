module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.TensorVariation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLinePaths
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed

/-! # Tensor products and base change of punctured-line variations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter _root_.Topology OAI.Analysis.Nash

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {a : n → ℤ} {b : m → ℤ}

section fiber

variable {K : IntermediateField ℚ ℂ} {I : Type*} {h : HT → I}
  {X : RSys K I n} {Y : RSys K I m}

variable
  (ha : ∀ k v, v ∈ X.W h k ↔ ∀ i, k < a i → v i = 0)
  (hb : ∀ k v, v ∈ Y.W h k ↔ ∀ j, k < b j → v j = 0)

include ha in
private theorem single_mem_W (i : n) {k : ℤ} (hi : a i ≤ k) (z : ℂ) :
    Pi.single i z ∈ X.W h k := by
  refine (ha _ _).mpr fun j hj => Pi.single_eq_of_ne ?_ _
  rintro rfl
  exact not_lt.mpr hi hj

include ha hb in
theorem tensor_mem_W_iff (hX : X.IsMHS h) (hY : Y.IsMHS h) (k : ℤ) (v) :
    v ∈ (X.tens Y).W h k ↔ ∀ i, k < a i.1 + b i.2 → v i = 0 := by
  rw [hX.exhausts.tens_W hY.exhausts]
  constructor
  · rintro hv ⟨i, j⟩ (hij : k < a i + b j)
    let S : Submodule ℂ (n × m → ℂ) := LinearMap.ker (LinearMap.proj (i, j))
    suffices convSub vecTensor (X.W h) (Y.W h) k ≤ S from this hv
    refine convSub_le fun p q hpq => Submodule.map₂_le.mpr fun x hx y hy => ?_
    change x i * y j = 0
    by_cases hi : p < a i
    · exact mul_eq_zero.mpr (.inl ((ha _ _).mp hx i hi))
    · exact mul_eq_zero.mpr (.inr ((hb _ _).mp hy j (by omega)))
  · intro hv
    rw [← Finset.univ_sum_single v]
    apply Submodule.sum_mem
    rintro ⟨i, j⟩ -
    by_cases hij : k < a i + b j
    · rw [hv _ hij, Pi.single_zero]
      exact Submodule.zero_mem _
    have hj : b j ≤ k - a i := by omega
    have := apply_mem_convSub vecTensor (single_mem_W ha i le_rfl 1)
      (single_mem_W hb j hj (v (i, j)))
    rwa [vecTensor_single_single, one_mul, add_sub_cancel] at this

end fiber

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

section

variable {fm : HT → GL m ℂ} {fn : HT → GL n ℂ} {wm : m → ℕ} {wn : n → ℕ}

lemma hodgeSystem_tensor :
    hodgeSystem (fun z => glTens (fm z, fn z)) =
      (hodgeSystem fm).tens (hodgeSystem fn) :=
  RSys.ext (map_one glTens).symm rfl

lemma IsWeightAdapted.highF (h : IsWeightAdapted fm wm) {p : ℤ} (hp : 1 ≤ p) :
    (hodgeSystem fm).F id p = ⊥ :=
  bot_unique (((hodgeSystem fm).anti_F id hp).trans h.F_one.le)

lemma IsWeightAdapted.tensor (hm : IsWeightAdapted fm wm) (hn : IsWeightAdapted fn wn) :
    IsWeightAdapted (fun z => glTens (fm z, fn z)) (fun i => wm i.1 + wn i.2) where
  isMHS := by
    rw [hodgeSystem_tensor]
    exact hm.isMHS.tens hn.isMHS
  mem_W w v := by
    rw [hodgeW, hodgeSystem_tensor]
    simpa only [Nat.cast_add, neg_add] using
      tensor_mem_W_iff (a := fun i => -(wm i : ℤ)) (b := fun i => -(wn i : ℤ))
        hm.mem_W hn.mem_W hm.isMHS hn.isMHS w v
  F_one := by
    rw [hodgeF, hodgeSystem_tensor, hm.isMHS.exhausts.tens_F hn.isMHS.exhausts]
    refine bot_unique (convSub_le fun i j hij => ?_)
    rcases show 1 ≤ i ∨ 1 ≤ j by omega with hi | hj
    · rw [hm.highF hi]
      simp
    · rw [hn.highF hj]
      simp

lemma tendsto_hod_tensor {α : Type*} {l : Filter α}
    {gm : α → HT → GL m ℂ} {gn : α → HT → GL n ℂ}
    (hm : Tendsto gm l (𝓝 fm)) (hn : Tendsto gn l (𝓝 fn)) :
    Tendsto (fun x z => glTens (gm x z, gn x z)) l
      (𝓝 (fun z => glTens (fm z, fn z))) :=
  tendsto_pi_nhds.mpr fun z =>
    (continuous_glTens.tendsto (fm z, fn z)).comp
      ((tendsto_pi_nhds.mp hm z).prodMk_nhds (tendsto_pi_nhds.mp hn z))

end

/-! ## Punctured-line operations -/

namespace PuncturedLineVariation

variable {ι : Type} {x : ι → ℂ} {B : PuncturedLineFamily x}

lemma eq_of {W V : PuncturedLineVariation B n} (w : W.wt = V.wt) (e : W.mon = V.mon)
    (h : W.hod = V.hod) : W = V := by
  cases W; cases V; cases w; cases e; cases h; rfl

def tensor (W : PuncturedLineVariation B m) (V : PuncturedLineVariation B n) : PuncturedLineVariation B (m × n) where
  wt i := W.wt i.1 + V.wt i.2
  mon y p := glTens (W.mon y p, V.mon y p)
  mon_mul y p q hp hq := by
    rw [W.mon_mul y p q hp hq, V.mon_mul y p q hp hq, ← map_mul]
    rfl
  mon_loc y p hp := by
    filter_upwards [W.mon_loc y p hp, V.mon_loc y p hp] with z hw hv
    rw [hw, hv]
  hod y p z := glTens (W.hod y p z, V.hod y p z)
  continuous_hod yp hp :=
    tendsto_hod_tensor (W.continuous_hod yp hp).tendsto (V.continuous_hod yp hp).tendsto
  intertwine y _ p q hp hq z := by
    dsimp only
    rw [map_glTens, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext (W.intertwine y p q hp hq z)
      (V.intertwine y p q hp hq z))
  adapted y p hp := (W.adapted y p hp).tensor (V.adapted y p hp)

/-- Stationary in line direction. -/
def constantAlongLine (B : PuncturedLineFamily x) (wt : n → ℕ) (f : (ι → ℂ) → HT → GL n ℂ)
    (hf : ContinuousOn f B.U)
    (ha : ∀ y ∈ B.U, IsWeightAdapted (f y) wt) : PuncturedLineVariation B n where
  wt := wt
  mon _ _ := 1
  mon_mul _ _ _ _ _ := (mul_one _).symm
  mon_loc _ _ _ := Eventually.of_forall fun _ => rfl
  hod y _ := f y
  continuous_hod := hf.comp continuous_fst.continuousOn (fun _ h => (h.2 0).1)
  intertwine _ _ _ _ _ _ _ := by dsimp only; rw [map_one, one_mul, mul_one]
  adapted y _ hp := ha y (hp.2 0).1

end PuncturedLineVariation

section

open scoped unitInterval
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {x : ι → ℂ} {x' : κ → ℂ}
  {B : PuncturedLineFamily x} {C : PuncturedLineFamily x'}

namespace PuncturedLineFamily

/-- Base change (keeping the line, or further restricting it). -/
structure BasechangeMap (C : PuncturedLineFamily x') (B : PuncturedLineFamily x) where
  f : (κ → ℂ) → (ι → ℂ)
  analytic : AnalyticOnNhd ℂ f C.U
  center : f x' = x
  ord {y z} : C.AvoidsPole y z → B.AvoidsPole (f y) z

lemma BasechangeMap.valid (i : C.BasechangeMap B) {y a b} {p : Path a b} (hp : C.Valid y p) :
    B.Valid (i.f y) p :=
  fun t => i.ord (hp t)

lemma BasechangeMap.mark (i : C.BasechangeMap B) {y} {p : C(I, ℂ)} (hp : C.IsBasedPath y p) :
    B.IsBasedPath (i.f y) p :=
  ⟨hp.1, fun t => i.ord (hp.2 t)⟩

/-- Map to a marked arc (forget source line). -/
structure ArcMap (C : PuncturedLineFamily x') (B : PuncturedLineFamily x) where
  f : (κ → ℂ) → (ι → ℂ)
  g : (κ → ℂ) → ℂ
  analytic_f : AnalyticOnNhd ℂ f C.U
  analytic_g : AnalyticOnNhd ℂ g C.U
  center : f x' = x
  valid {y} : y ∈ C.U → B.Valid (f y) (.segment 0 (g y))

end PuncturedLineFamily

def PuncturedLineVariation.pull (W : PuncturedLineVariation B n) (i : C.BasechangeMap B) : PuncturedLineVariation C n where
  wt := W.wt
  mon y := W.mon (i.f y)
  mon_mul y p q hp hq := W.mon_mul _ p q (i.valid hp) (i.valid hq)
  mon_loc y p hp := by
    have h : Tendsto (fun z => i.f z.1) (𝓝 (y, p)) (𝓝 (i.f y)) :=
      (i.analytic _ hp.source.1).continuousAt.tendsto.comp (continuous_fst.tendsto (y, p))
    exact (h.prodMk_nhds (continuous_snd.tendsto (y, p))).eventually
      (W.mon_loc _ p (i.valid hp))
  hod y := W.hod (i.f y)
  continuous_hod := by
    have m : Set.MapsTo Prod.fst {z : (κ → ℂ) × C(I, ℂ) | C.IsBasedPath z.1 z.2} C.U :=
      fun _ h => (h.2 0).1
    have h : ContinuousOn (fun z : (κ → ℂ) × C(I, ℂ) => (i.f z.1, z.2)) {z | C.IsBasedPath z.1 z.2} :=
      (i.analytic.continuousOn.comp continuous_fst.continuousOn m).prodMk
        continuous_snd.continuousOn
    exact W.continuous_hod.comp h (fun _ hp => i.mark hp)
  intertwine y _ p q hp hq := W.intertwine _ p q (i.valid hp) (i.valid hq)
  adapted y p hp := W.adapted _ p (i.mark hp)

def PuncturedLineVariation.atArc (W : PuncturedLineVariation B n) (i : C.ArcMap B) : PuncturedLineVariation C n :=
  constantAlongLine C W.wt
    (fun y => W.hod (i.f y) (Path.segment 0 (i.g y)).toContinuousMap)
    (fun y hy => W.hod_limit (i.valid hy)
      (i.analytic_f.continuousOn y hy).tendsto
      (.segment tendsto_const_nhds (i.analytic_g.continuousOn y hy).tendsto))
    (fun _ hy => W.adapted _ _ (i.valid hy).mark)

end

/-! ## Block API -/

end OAI.NumberTheory.Transcendence.IteratedPeriods
