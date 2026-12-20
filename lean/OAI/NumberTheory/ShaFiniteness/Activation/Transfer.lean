module

public import OAI.NumberTheory.ShaFiniteness.Activation.Receipt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open OAI.NumberTheory.HeckeWeil.AR Stage Obj Filter Activation MeasureTheory

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable {A : W.Bundle}

theorem Fee.price_comap {f k} (hf : A.Fee A f k) (hs : Function.Surjective f)
    {Y} (hy : A.Good Y) :
    A.price Y ≤ A.price (f.comap Y) + k := by
  have h := hf.grade ⊤ Y
  rw [top_inf_eq, Hom.map_top, Hom.range_eq_top.mpr hs, top_sup_eq,
    deg_top, hy.price, (hf.rational.comap hy).price,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  linarith

variable {S : A.Bases} {s : ∀ᶠ v in cofinite, S v = A.base v}
variable {L : A.Bases} {l : ∀ᶠ v in cofinite, L v = A.base v}

variable {f : A.obj ⟶ₒ A.obj} {k : ℝ}

theorem balance_comap
    (hf : (A.modify S s).Fee (A.modify S s) f k)
    (hs : Function.Surjective f)
    (I : Finset V) (hI : ∀ v ∉ I, S v = A.base v ∧ L v = A.base v)
    {X Y} (hy : A.Good Y) (he : f.comap Y = X) :
    A.balance X ≤ A.receipt L l Y + k +
      ∑ v ∈ I, wt v * ((A.red v X).idx (S v) (A.base v) - (A.red v Y).idx (S v) (L v)) := by
  have hy' : (A.modify S s).Good Y := A.good_modify.mpr hy
  have hx : A.Good X := he ▸ A.good_modify.mp (hf.rational.comap hy')
  have h := hf.price_comap hs hy'
  rw [he, A.price_modify_diff S s L l I
      (fun v hv => (hI v hv).1.trans (hI v hv).2.symm) hy,
    A.price_modify_sum S s I (fun v hv => (hI v hv).1) hx] at h
  rw [balance, receipt]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

variable [FlagTheory.{1}]

theorem tally_transfer
    (hf : (A.modify S s).Fee (A.modify S s) f k)
    (hs : Function.Surjective f)
    (I : Finset V) (hI : ∀ v ∉ I, S v = A.base v ∧ L v = A.base v)
    {x y} (hx : Simple x) (hy : SimpleOn A.stock y)
    (he : ∀ t, f.comap (cut y t) = cut x t)
    {a b} (hab : a ≤ b)
    (e : V → ℝ)
    (hv : ∀ v ∈ I,
      (∫ t in Set.Ioc a b, ((A.red v (cut x t)).idx (S v) (A.base v) -
        (A.red v (cut y t)).idx (S v) (L v))) ≤ e v) :
    tally A.balance x a b ≤ tally (A.receipt L l) y a b + (b-a)*k +
      ∑ v ∈ I, wt v * e v := by
  let e' (v : V) (t) :=
    (A.red v (cut x t)).idx (S v) (A.base v) - (A.red v (cut y t)).idx (S v) (L v)
  let μ := volume.restrict (Set.Ioc a b)
  have he' (v) : Integrable (fun t => wt v * e' v t) μ :=
    ((hx.integrableOn (fun X => (A.red v X).idx (S v) (A.base v))).sub
      (hy.simple.integrableOn (fun X => (A.red v X).idx (S v) (L v)))).const_mul (wt v)
  have hsum : Integrable (fun t => ∑ v ∈ I, wt v * e' v t) μ :=
    integrable_finsetSum _ fun v _ => he' v
  have hy' : Integrable (fun t => A.receipt L l (cut y t)) μ := hy.simple.integrableOn _
  have hk : Integrable (fun _ => k) μ := integrable_const _
  rw [← tally_const y k hab]
  unfold tally
  refine (integral_mono (hx.integrableOn _) ((hy'.add hk).add hsum) (fun t =>
    balance_comap hf hs I hI (hy.mem t) (he t))).trans ?_
  rw [integral_add' (hy'.add hk) hsum, integral_add' hy' hk,
    integral_finsetSum I (fun v _ => he' v)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun v h => ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hv v h) (W.pos v).le

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
