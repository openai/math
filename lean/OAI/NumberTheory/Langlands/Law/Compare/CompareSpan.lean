module

public import OAI.NumberTheory.Langlands.Law.Swap.API
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Heterogeneous exchange produces an approximate intertwining span

For use in comparison of laws.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Law.Compare

open CategoryTheory.Langlands

open Swap
open scoped Ac

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {ι : Type} {H : Bool → A} (f : ∀ s, ι → Mor (H s) (H s))

/-- Two operator tuples with common mass d. The span between them
after (possibly different) batteries should be a conjugation, modulo
rank errors at most r. -/
def span (d r : ℝ) : Prop :=
  ∃ (V : Bool → A) (X : A) (p : ∀ s, Mor X (H s ⊗ₒ V s)),
    (∀ s, len A (V s) = 1) ∧ len A X ≤ d + r ∧
    (∀ s, d - r ≤ (len A).rk (p s)) ∧
    ∀ i, ∃ (Y : A) (a b : Mor X Y) (q : ∀ s, Mor Y (H s ⊗ₒ V s)),
      len A Y ≤ len A X + r ∧
      (∀ s, a ≫ₐ q s = p s) ∧
      (∀ s, b ≫ₐ q s = p s ≫ₐ (f s i ▷ₐ V s))

variable [TensorMeasured A] [QLinear A] [AllLengths A] [Swap.API]

theorem obtain_span [Fintype ι] (seed : HasSeed A) (ha : Aligned (point f))
    {d} (hd : 0 < d) (hm : ∀ s, len A (H s) = d)
    {ε : ℝ} (he : 0 < ε) : span f d (ε * d) := by
  obtain ⟨_,hs⟩ := seed
  obtain ⟨K,T,-,hp,r,J,-,h,g⟩ := heterogeneous hs (fun s => hm s ▸ hd) f ha ε he
  -- Scale down the exchange from object P to length d.
  let P := K.obj T
  obtain ⟨W,w⟩ := AllLengths.exists_len (C := A) _ (div_pos hd hp).le
  have sc : len A W * len A P = d := by rw [w,div_mul_cancel₀ _ hp.ne']
  let R := tRight W
  have hr : R.Scales (len A W) := tRight_scales _
  choose V e heq using fun s => ((K.seat (r s)).trans (.inl P W)).exists_mk
  let π (s : Bool) := bipro.proj (fun _ : Bool => P) s
  let p (D : Twin P) (s) := R.map (D.incl ≫ₐ π s) ≫ₐ (e s).inv
  have nn := (len A).nonneg W
  refine ⟨V,R J.obj,p J,?_,?_,?_,?_⟩
  · intro s
    apply mul_left_cancel₀ hd.ne'
    rw [mul_one,← hm s, ← len_tObj, (len A).iso (e s), hm s]
    exact (hr.len_mul _).trans sc
  · have k : len A J.obj ≤ len A P + ε * len A P :=
      (sub_le_iff_le_add'.mp (h false).1).trans (add_le_add_left ((len A).sb_le _) _)
    rw [hr.len_mul,← sc,mul_left_comm ε,← mul_add]
    exact mul_le_mul_of_nonneg_left k nn
  · intro s
    dsimp only [p]
    rw [(len A).rk_seq_monic _ (e s).inv_monic, hr.rk_mul,
      (len A).rk_incl_seq, ← sc,mul_left_comm ε,← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_comm.mp (h s).2) nn
  intro i
  let y := K.actions r i
  let D := J ⊔ y.push J
  refine ⟨R D.obj,
    R.map (D.lift J.incl (by rw [Sb.range_incl]; exact le_sup_left)),
    R.map (D.lift (J.incl ≫ₐ y) (by rw [Mor.range_seq, Sb.range_incl]; exact le_sup_right)),
    p D, ?_,?_,?_⟩
  · rw [hr.len_mul,hr.len_mul,← sc,mul_left_comm ε,← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (g i)) nn
  · intro
    unfold p
    rw [← Mor.seq_assoc,← R.map_seq,← Mor.seq_assoc,Sb.lift_incl]
  intro s
  have hy : y ≫ₐ π s = π s ≫ₐ (K.seat (r s)).insert (f s i) := bipro.map_proj ..
  have hw := congrArg (fun l => Port.insert l (f s i)) (heq s)
  rw [Port.insert_trans, Port.insert_inl, Port.insert_mk] at hw
  unfold p
  rw [← Mor.seq_assoc,← R.map_seq,← Mor.seq_assoc,Sb.lift_incl,Mor.seq_assoc,hy,
    ← Mor.seq_assoc,R.map_seq,Mor.seq_assoc,Mor.seq_assoc]
  change R.map _ = _ at hw
  rw [hw,Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]

end OAI.NumberTheory.Langlands.Law.Compare

