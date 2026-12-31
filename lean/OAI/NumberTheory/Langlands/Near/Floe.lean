module

public import OAI.NumberTheory.Langlands.Near.Glacier
public import OAI.ArithmeticGeometry.Langlands.FF.Witt

/-!
# Finite block trace via Witt coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands Langlands

open FF

variable [Theory] {p : ℕ} [Fact p.Prime] (I : Region) [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {S : Samples (summitBase p) H}
  {U : Levels H}

lemma block_shelf [Estimates] {x} (hx : Wintry S U x)
    (hi : ∀ t h, x (t,h) = x (t,1)) :
    block I x ∈ shelf p I H := by
  obtain ⟨r,re,ro,gap⟩ := ice_gap p I (err_pos p).le (err_small p)
  refine frozen (p := p) (closed_shelf ..) (fun _ m => pow_mem m)
    ((err_pos p).le.trans re) ro fun k => ?_
  let y := fun z => chill k (x z)
  have pow : block I y ^ p ^ k = block I x := Row.ext fun z => by
    rw [Row.pow_apply,block_apply,block_apply,← map_pow,chill_pow]
  refine ⟨block I y,pow,block_le ..,?_⟩
  obtain ⟨n,s,c,d⟩ := wintry_scalar S (hx.shift k)
    (fun t h => congrArg (chill k) (hi t h))
  refine ⟨∑ i ∈ s, ice I (c i) • ridge p I H n ^ i, sum_mem fun _ _ =>
    (shelf ..).smul_mem (pow_mem (ridge_shelf p I H n) _) _,?_⟩
  apply Row.bound'
  rintro ⟨t,h⟩
  rw [Row.sub_apply,block_apply]
  refine NA.sub_trans_le (gap _ _ (d t h)) ?_
  simpa using (ice_sums I s (fun i => c i * chill n t ^ i)).trans re

omit [Theory] in
lemma chill_raise (k : ℕ) (x : Snow p) : chill k (x ^ p ^ k) = x := by
  refine ext_melt fun n => ?_
  rw [melt_chill,map_pow,Nat.add_comm k,melt_pow]

omit [IsTopologicalGroup H] [CompactSpace H] [Theory] in
lemma wintry_digit {ι : Type} [Fintype ι]
    (x : ι → Snow p × H → Snow p) (hx : ∀ i, Wintry S U (x i)) (n : ℕ) :
    Wintry S U (fun z => (∑ i, WittVector.teichmuller p (x i z)).digit n) := by
  let L := flakes (S.closed_slice U)
  let y : ι → L := fun i => ⟨x i,hx i⟩
  let w := ∑ i, WittVector.teichmuller p (y i)
  have cw : Wintry S U (w.coeff n).val := (w.coeff n).property
  refine Eq.mp (congrArg _ (funext (fun z => ?_))) (cw.shift n)
  let e := (Pi.evalRingHom (fun _ : Snow p × H => Snow p) z).comp L.subtype
  have v : WittVector.map e w = ∑ i, WittVector.teichmuller p (x i z) := by
    simp only [w,map_sum,WittVector.map_teichmuller]
    rfl
  change chill n (e (w.coeff n)) = _
  rw [← v,← WittVector.map_coeff,← WittVector.digit_pow,chill_raise]

variable [WittData]

lemma witt_shelf [Estimates] (f : FieldRow p I H)
    (w : Snow p × H → WittVector p (Snow p))
    (hw : ∀ n, Wintry S U (fun z => (w z).digit n))
    (hf : ∀ z, B.ofWitt p (Fl p) I (w z) = f z)
    (hi : ∀ t h, f (t,h) = f (t,1)) :
    f ∈ shelf p I H := by
  have eq (t h) : w (t,h) = w (t,1) :=
    B.ofWitt_injective ((hf _).trans ((hi t h).trans (hf _).symm))
  let b (n : ℕ) := block I (fun z => (w z).digit n)
  have bs (n) : b n ∈ shelf p I H :=
    block_shelf I (hw n) (fun t h => congrArg (fun a => a.digit n) (eq t h))
  let g (n : ℕ) := (p : ℚ_[p])^n • b n
  have su : Summable g := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (err_pos p).le (err_small p)) fun n => ?_
    rw [norm_smul,norm_pow,Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (block_le ..)
  have total : ∑' n, g n = f := by
    refine Row.ext fun z => ?_
    rw [← hf]
    exact (su.hasSum.map (Row.eval z) (Row.continuous_eval z)).unique
      (B.hasSum_ofWitt (w z))
  rw [← total]
  refine (closed_shelf ..).mem_of_tendsto su.hasSum (.of_forall fun _ => sum_mem fun n _ => ?_)
  unfold g
  rw [← IsScalarTower.algebraMap_smul (Glass p I)]
  exact (shelf ..).smul_mem (bs n) _

lemma trace_block [Estimates] {x} (hx : Wintry S U x) :
    ∑ i, deck (rep U i) (block I x) ∈ shelf p I H := by
  let y i (t : Snow p × H) := x (t.1,t.2*rep U i)
  refine witt_shelf I _ _ (wintry_digit y (fun i => wintry_deck S hx (rep U i))) ?_ ?_
  · intro z
    rw [map_sum, Row.sum_apply]
    exact Finset.sum_congr rfl fun i _ => B.ofWitt_teichmuller (y i z)
  · rw [← (level_slab (block_slab I hx)).base_rep]
    intros; rfl

variable {I}

lemma trace_slab [Estimates] {f} (hf : f ∈ slab I S U) :
    ∑ i, deck (rep U i) f ∈ shelf p I H := by
  let tr : FieldRow p I H →ₗ[Glass p I] FieldRow p I H := {
    toFun g := ∑ i, deck (rep U i) g
    map_add' x y := by simp only [map_add, Finset.sum_add_distrib]
    map_smul' a x := by simp [Finset.smul_sum]
  }
  exact slab_linear (Z := (shelf ..).toSubmodule.comap tr)
    ((closed_shelf ..).preimage (continuous_finsetSum _ fun _ _ => continuous_deck _))
    (fun _ => trace_block I) hf

end OAI.NumberTheory.Langlands.Near
