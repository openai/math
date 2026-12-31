module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Entry.Diff
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Enlarge

/-!
# Field transfer

Paper 7 K1. Price bookkeeping for the tube readings. After transfer,
we recover the costs of buying differences by heating the destination
variables. The entry setup is always available at a prime with the
stated optical laws (using arbitrary large sample extensions).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set
open Filter EN

variable {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom} {J : Job}
  {w : Bench O J} {F : Type} [Field F] [Finite F]

namespace Entry

variable (e : Entry w F)
include e

omit [Finite F] in
lemma log_card : Real.log (Nat.card F) = J.W := by
  rw [Nat.card_congr e.iso.toEquiv,← e.K.width_zero,e.width]

variable [FiniteAPI B.geo] [TapAPI B]

lemma uses_original : UsesCtx e.keys e.original :=
  .and (.tap (.const _) e.uses_x) (.tap (.const _) e.uses_z)

lemma uses_recovered : UsesCtx e.keys e.recovered :=
  .and (.tap (.const _) e.uses_x) (.tap (.const _) e.uses_y)

variable [PriceAPI B] [ShadeJoinAPI B] [O.OK] [B.OK] [EmCore B.geo]

omit [O.OK] [EmCore B.geo] in
private lemma cost (i : ℕ) {s} (hs : MeasurableSet s) {c} (hc : 0 ≤ c) :
    price J.δ (fun M : Model B => M.Tap (fun _ => c) (leaf i s F)) =
      ω.real s * J.W * (c + J.δ * c^2) := by
  rw [price_tap J.δpos.le i hs F (IsTap.const _) (Eventually.of_forall fun _ => hc),
    e.log_card,setIntegral_const,smul_eq_mul]
  ring

omit [EmCore B.geo] in
lemma price_recovered :
    price J.δ e.recovered =
      cap J.δ (w.probe (J.boxA J.ceiling)) + cap J.δ (w.probe (J.boxB J.ceiling)) := by
  have hc := J.ceiling_pos.le
  unfold recovered x y
  rw [PriceAPI.indep J.δpos.le
      (UsesCtx.tap (.const _) (uses_leaf (mem_singleton e.i)))
      (UsesCtx.tap (.const _) (uses_leaf (mem_singleton e.k)))
      (disjoint_singleton.2 e.apart),
    e.cost _ J.anchor_sec.meas hc,e.cost _ J.drive_sec.meas hc,
    w.cap_boxA hc,w.cap_boxB hc]

/-- Comparison by decoupling. -/
lemma price_original :
    price J.δ w.start ≤ price J.δ e.original := by
  let A := J.boxA J.ceiling
  let D := J.boxB J.ceiling
  let hA := J.boxA_scoped J.ceiling_pos.le
  let hD := J.boxB_scoped J.ceiling_pos.le
  let C := fun M => e.original M ∧ w.read M e.deltaA A
  let C' := fun M => C M ∧ w.read M e.deltaB D
  have hu : Uses univ e.deltaA :=
    (e.uses_x.mono (subset_univ _)).map₂ (w.uses_x.mono (subset_univ _))
      (fun x y => Sample.incl e.sub (e.iso x) - y)
  have hv : Uses univ e.deltaB :=
    (e.uses_y.mono (subset_univ _)).map₂ (w.uses_y.mono (subset_univ _))
      (fun x y => Sample.incl e.sub (e.iso x) - y)
  have hC : UsesCtx univ C :=
    e.uses_original.globalize.and (.read hu)
  have hC' : UsesCtx univ C' := hC.and (.read hv)
  have hL : UsesCtx w.keys w.start :=
    .and (.and (.read w.uses_x) (.read w.uses_y)) (.read w.uses_z)
  have lo := PriceAPI.decouple J.δpos.le hC' hL e.uses_recovered e.fresh
    (fun _ h => e.start ⟨h.1.2,h.2⟩ h.1.1)
    (fun _ h => e.recover ⟨h.1.2,h.2⟩)
  rw [e.price_recovered] at lo
  have hi := PriceAPI.promote (D := C) J.δpos.le e.uses_original le_rfl
    (w.probe_pos hA) hu (fun M _ => ⟨hu.cyl,M.low _ _ hu⟩) (fun _ => And.intro)
  have hi' := PriceAPI.promote (D := C') J.δpos.le hC le_rfl
    (w.probe_pos hD) hv (fun M _ => ⟨hv.cyl,M.low _ _ hv⟩) (fun _ => And.intro)
  rw [cap_anchor_zero] at hi hi'
  linarith

lemma bound (hw : w.Gap) :
    J.goal ≤ outputCost B J.t J.m e.x e.y J.δ J.prior J.H := by
  change _ ≤ price J.δ e.original - price J.δ (fun M : Model B =>
    M.Tap (fun _ => J.prior) (leaf e.i J.anchor F))
  rw [le_sub_iff_add_le,e.cost _ J.anchor_sec.meas J.prior_nonneg,
    ← w.cap_boxA J.prior_nonneg]
  exact le_trans hw e.price_original

end Entry

variable [IsAlgClosed (Ball p 0)]

private lemma setup (O : Optic B p .zoom) (J : Job)
    (F : Type) [Field F] [Finite F] [CharP F p] (hF : Real.log (Nat.card F) = J.W)
    {i k : ℕ} (hne : i ≠ k) :
    ∃ (w : Bench O J) (e : Entry w F), e.i = i ∧ e.k = k := by
  let := ZMod.algebra F p
  let := ZMod.algebra (Ball p 0) p
  have : Module.Finite (ZMod p) F := Module.Finite.of_finite
  let f : F →+* Ball p 0 := (IsAlgClosed.lift (R := ZMod p)).toRingHom
  let K := Sample.ofMap f
  let g := K.codRestrict f (fun x => ⟨x,rfl⟩)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y,h⟩ := K.mem x
    exact ⟨y, K.injective h⟩
  let iso := RingEquiv.ofBijective g ⟨g.injective,hg⟩
  have hK : K.width = J.W := by
    rw [K.width_zero,← Nat.card_congr iso.toEquiv,hF]
  obtain ⟨A,hA,h⟩ := Sample.large J.width K.finite
  let w : Bench O J := ⟨A,hA,i+k+1,i+k+2,by omega⟩
  have hw : Disjoint w.keys {i,k} := by
    rw [disjoint_left]
    change ∀ ⦃x⦄, x ∈ ({i+k+1,i+k+2} : Set ℕ) → _
    simp; omega
  exact ⟨w,⟨i,k,hne,hw,K,hK,iso,fun _ => h _⟩,rfl,rfl⟩

variable [FiniteAPI B.geo] [TapAPI B] [PriceAPI B] [ShadeJoinAPI B] [O.OK] [B.OK]
  [EmCore B.geo]

/-- K1. -/
theorem fullPrice_of_gap (gap : ∀ J (w : Bench O J), w.Gap) :
    FullPrice B p where
  bound {X t} ht {m} hm hm' {δ H h} hH hδ hδ' hh hh' F _ _ _ {i k} hne := by
    have hF : 1 / 2 ≤ Real.log (Nat.card F) := by
      apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2) _)
      · simpa [show (1:ℝ) - 2⁻¹ = 1 / 2 by norm_num] using
          Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      · let := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact_mod_cast (Fintype.one_lt_card : 2 ≤ Fintype.card F)
    rcases hh'.eq_or_lt with rfl|lt
    · apply le_trans _ (sub_nonneg.mpr (PriceAPI.mono
        (pos_of_mul_pos_left (ht.big.inv_pos.trans_le hδ) hH.le).le
        (.and (.tap (.const _) (uses_leaf (mem_univ i)))
          (.tap (.const _) (t.uses_chain m (uses_leaf (mem_univ _)) (uses_leaf (mem_univ _)) _)))
        (fun _ => And.left)))
      rw [sub_self,zero_pow (by norm_num),mul_zero,add_zero,zero_sub,mul_neg,neg_nonpos]
      exact mul_nonneg (mul_nonneg ht.mass_pos.le ((by norm_num : (0:ℝ) ≤ 1 / 2).trans hF))
        (mul_nonneg (ht.big.ip_pos _).le hH.le)
    · let J : Job := ⟨X,t,ht,m,hm,hm',_,hF,H,h,hh,lt,δ,hδ,hδ'⟩
      obtain ⟨w,e,rfl,rfl⟩ := setup O J F rfl hne
      have hz : J.prior = h * weight X m / ratio X := by
        rw [Job.prior,J.αeq,div_div_eq_mul_div]
      rw [← hz]
      exact e.bound (gap J w)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
