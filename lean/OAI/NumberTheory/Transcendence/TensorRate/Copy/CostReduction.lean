module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.GradedSum
public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Packing
public import OAI.NumberTheory.Transcendence.TensorRate.Copy.UniformBounds
public import OAI.NumberTheory.Transcendence.TensorRate.Patch

/-!
# Coupon floor

Apply the volume bound. Budget prices for a two-error
table on one tile (including reserve for powering).
Translate it into volume price after adding probes.
See OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Coupon for close ideas; also compare
Midway (debt).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset Filter
open scoped Classical

variable {X Y Z J E K : Type} [RCLike K]

/-! ## Paying with a catalyst -/

lemma Tight.append [Fintype X] [Fintype Y] (f : Z ≃ X × Y)
    {m r B} {x z : X → K} (h : Tight m r B x z)
    (y : Y → K) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    Tight m r B (tmul x y ∘ f) (tmul z y ∘ f) := by
  obtain ⟨l,h₁,h₂⟩ := h
  have cost (x : X → K) : fro (tmul x y ∘ f) = fro x * fro y :=
    (fro_equiv f _ (tmul x y) fun _ => rfl).trans (fro_prod ..)
  refine ⟨tmul l y ∘ f, ?_, ?_⟩
  · rw [cost,cost,mul_right_comm (fro x)]
    exact mul_le_mul_of_nonneg_right h₁ (fro_nonneg _)
  have eq (x z : X → K) :
      tmul x y ∘ f - tmul z y ∘ f = tmul (x-z) y ∘ f :=
    funext fun _ => (sub_mul ..).symm
  cases m with
  | none => exact (eq x z).trans (congrArg (fun a => tmul a y ∘ f) h₂)
  | some d =>
    have grade (x : X → K) (a : ℤ) (h : ∀ i, Grid d a (x i)) (i) :
        Grid d a ((tmul x y ∘ f) i) := by
      simp only [Function.comp_apply, tmul_apply]
      rcases hy (f i).2 with h'|h'
      · rw [h',mul_zero]; exact Grid.zero
      · rw [h',mul_one]; apply h
    exact ⟨grade _ _ h₂.1, by rw [eq,eq]; exact grade _ _ h₂.2⟩

section
variable (b d : Bundle E) (J : Type) (t : ℕ)

lemma stack_bin [Fintype J] (x) :
    stackY K b J t x = 0 ∨ stackY K b J t x = 1 := by
  rw [or_comm, ← mul_right_eq_self₀]
  simp +contextual [stackY,tpow,← prod_mul_distrib,Bundle.Y_apply]

def fan : Tiles (b.append d) J t ≃ Tiles b J t × Tiles d J t :=
  let k := (Equiv.arrowCongr (Equiv.refl (Fin t)) (b.split d)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  (Equiv.arrowCongr (Equiv.refl J) k).trans (Equiv.arrowProdEquivProdArrow _ _ _)

lemma fan_local [Add E] (o : J → E) :
    (stack (b.append d) o t).Local ((stack b o t).prod (stack d o t)) (fan b d J t) :=
  fun _ _ _ h =>
    ⟨fun j i s hs => (b.split_local d s (h j i s hs)).1,
      fun j i s hs => (b.split_local d s (h j i s hs)).2⟩

lemma fan_ideal [Fintype J] :
    stackY K (b.append d) J t =
      tmul (stackY K b J t) (stackY K d J t) ∘ fan b d J t := by
  ext
  simp only [Function.comp_apply,stackY,tpow,tpi_apply,Bundle.append_Y,tmul_apply,
    prod_mul_distrib]
  rfl

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma Spatial.wid_eq [Patch] (p : Spatial K E) (s : Finset E) : wid p.1 s = W s := by
  rw [wid,Patch.width _ p.2]
  congr 1
  ext
  simp

/-- Credit to add for returning d. -/
def credit (p : Price K E) (d : Bundle E) :=
  d.charge W - p (tensorObj d.layout (d.Y K))

def shift (p : Price K E) (o : E) := p.pull (o + ·)

omit [BorelSpace E] in
lemma expPrice [Fintype J]
    {b : Bundle E} (d : Bundle E) (o : J → E)
    {m r B t} {z : Tiles b J t → K}
    (hz : Tight m r B (stackY K b J t) z) {c : ℝ}
    (h : ∀ p : Price K E, Short p → Fits p (tensorObj (stack b o t) z)
      (∑ j, t * (c + credit (shift p (o j)) d))) :
    ∃ z, Tight m r B (stackY K (b.append d) J t) z ∧
      ∀ p : Price K E, Short p →
        Fits p (tensorObj (stack (b.append d) o t) z)
          ((c + d.charge W) * ↑(Fintype.card J * t)) := by
  rw [fan_ideal]
  refine ⟨_, hz.append _ _ (stack_bin _ _ _), fun p hp => ?_⟩
  rw [Function.comp_def, tensorObj_equiv _ (fan_local b d J t o)
    (y := tmul z (stackY K d J t)) (fun _ => rfl), tensorObj_prod]
  have pd :
      Fits p (tensorObj (stack d o t) (stackY K d J t))
        (∑ j, t * shift p (o j) (tensorObj d.layout (d.Y K))) := by
    rw [stack,stackY,tensorObj_pi]
    refine Fits.prod (fun j => ?_)
    rw [tensorObj_power,tensorObj_map]
    exact (fits_pull.mp (fits_self _ _)).pow _
  refine ((h p hp).mul pd).mono ?_
  simp only [credit, ←sum_add_distrib,←mul_add, add_assoc,sub_add_cancel,sum_const,card_univ,
    nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

namespace GradedSum

variable {I R : Type} [Fintype I]
variable {b : Bundle E} {s : Finset E} {c u v : ℝ}
variable {t : GradedSum I R b.Index K} {l : I → ℝ}

/-- Price budgets at every Short price, allowing credit for d. -/
def PriceBudget (t : GradedSum I R b.Index K) (s : Finset E) (u v c : ℝ) (l : I → ℝ) (d : Bundle E) :=
  ∀ p : Price K E, Short p → ∀ i : I, Fits p (tensorObj b.layout (t.val i))
    (t.affineBudget u v (c + credit p d) i - wid p s * l i)

lemma back [Patch]
    (h : ∀ p : Spatial K E, ∀ i : I, Fits p.1 (tensorObj b.layout (t.val i))
      (t.affineBudget u v c i - W s * l i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d, t.PriceBudget s u v (c+δ) l d := by
  let f (i : {i // tensorObj b.layout (t.val i) ≠ 0}) (p : Price K E) :=
    p (tensorObj b.layout (t.val i)) - (t.affineBudget u v c i - wid p s * l i) - δ
  have hf (i) : Continuous (f i) :=
    ((Price.continuous_eval _).sub (continuous_const.sub
      ((Price.continuous_eval _).mul continuous_const))).sub continuous_const
  have hs (p : Spatial K E) (i) : f i p.1 < 0 := by
    unfold f
    rw [Spatial.wid_eq]
    linarith only [h p i i.2, hδ]
  obtain ⟨d,-,g⟩ := probes_general hf hs
  refine ⟨d, fun p hp i hi => ?_⟩
  have e := g p hp ⟨i,hi⟩
  simp only [f,affineBudget] at e
  unfold affineBudget credit
  linarith only [e]

variable {m : Mode} {B : ℕ} {d : Bundle E}

omit [BorelSpace E] [Fintype I] in
lemma PriceBudget.shifted (h : t.PriceBudget s u v c l d)
    {p : Price K E} (hp : Short p) (o : E) (i : I) :
    Fits p (tensorObj (b.layout.map (o + ·)) (t.val i))
      (t.affineBudget u v (c + credit (shift p o) d) i - wid p (s.image (o + ·)) * l i) := by
  have hs : Short (shift p o) := by
    intro x y
    rw [shift, Price.d_pull]
    exact (hp ..).trans_eq (dist_add_left _ _ _)
  have e : wid (shift p o) s = wid p (s.image (o + ·)) := by
    rw [wid,shift,Price.width_pull]
    exact width_value _ (by simp [Set.range_comp])
  rw [tensorObj_map,←e]
  exact fits_pull.mp (h _ hs i)

variable [Fintype R]

omit [BorelSpace E] in
lemma PriceBudget.volPrice (h : t.PriceBudget s u v c l d)
    (ht : t.Validates m B (b.Y K))
    (hb : b.On s) (hl : Kraft l) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {δ : ℝ} (hδ : 0 < δ) :
    VolPrice K (b.append d) (c + δ + d.charge W) := by
  let σ := (δ/2)/(u + v + 1)
  have sp : 0 < σ := by unfold σ; positivity
  have small : (u + v) * σ ≤ δ/2 :=
    calc
      _ ≤ (u+v+1) * σ := by gcongr ?_ * _; linarith
      _ = _ := mul_div_cancel₀ _ (by positivity)
  refine ⟨m,ht.radix,σ,sp,B,?_⟩
  intro J _ _ o
  let L j := b.layout.map (o j + ·)
  let a j := s.image (o j + ·)
  let r := univ.biUnion a
  have hL (j) : (L j).supp ⊆ a j := by
    unfold L a
    rw [Layout.supp_map,coe_image]
    exact Set.image_mono hb.supp
  have hr (j) : a j ⊆ r := subset_biUnion_of_mem a (mem_univ _)
  obtain ⟨M,Mp,cap⟩ : ∃ M : ℝ, 0 < M ∧ ∀ p : Price K E, Short p → wid p r ≤ M := by
    obtain ⟨w,g⟩ := (Price.compact (K:=K) (dist (α:=E))).bddAbove_image
      (show Continuous (fun p => wid p r) from Price.continuous_eval _).continuousOn
    exact ⟨max w 1, by positivity, fun p hp => (g (Set.mem_image_of_mem _ hp)).trans (le_max_left ..)⟩
  filter_upwards [eventually_bits_types I (div_pos (half_pos hδ) Mp),
    eventually_gt_atTop (0:ℕ)] with n hn np
  dsimp only
  let N := Fintype.card J * n
  let q := σ * N
  have tight := ((ht.power (Fin n)).power J).tight q (by unfold q N; positivity)
  rw [Fintype.card_fin,mul_assoc,mul_comm n] at tight
  apply expPrice d o tight
  intro p hp
  apply Fits.mono (pay_cut L a hL r hr hl hu hv
    (fun j => c + credit (shift p (o j)) d)
    (fun j i => h.shifted hp (o j) i) n q)
  have overhead :
      wid p r * (Fintype.card J * bits (I → Fin (n+1))) ≤ δ/2 * N :=
    calc
      _ ≤ M * (Fintype.card J * ((δ/2)/M*n)) := by
        gcongr
        · exact mul_nonneg (by positivity) (bits_nonneg _)
        · exact cap p hp
      _ = _ := by unfold N; push_cast; field_simp
  have decay : (u + v) * q ≤ δ/2 * N := by
    unfold q
    rw [←mul_assoc]
    gcongr
  simp only [mul_add,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [N,Nat.cast_mul] at overhead decay
  linarith only [overhead,decay]

/-- Coupon price floor. -/
lemma coupon [VolumeBound] [Patch] [Nontrivial E] (flat : AdmitsRationalPrice E)
    (ht : t.Validates m B (b.Y K))
    (hb : b.On s) (hl : Kraft l) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h : ∀ p : Spatial K E, ∀ i : I, Fits p.1 (tensorObj b.layout (t.val i))
      (t.affineBudget u v c i - W s * l i)) :
    b.charge W ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨d,hd⟩ := back h (half_pos hε)
  have nd := charge_nonneg d
  have cost := hd.volPrice ht hb hl hu hv (half_pos hε)
  have floor := VolumeBound.floor K E flat _ _ (by positivity) cost
  rw [Bundle.append_charge] at floor
  linarith only [floor]

end GradedSum
end OAI.NumberTheory.Transcendence.TensorRate.Copy
