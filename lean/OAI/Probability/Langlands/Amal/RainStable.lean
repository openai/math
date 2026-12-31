module

public import OAI.Probability.Langlands.Amal.Rain
public import OAI.NumberTheory.Langlands.Law.Ladder
import OAI.Probability.Langlands.Amal.Slots.LoomOps
import OAI.Probability.Langlands.Amal.CleanWord
import OAI.NumberTheory.Langlands.SeedTransport
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# The grid has no long regular ladders
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter Grid

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Tensor A]

private theorem separate {X : A} (f : Arr S X X) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ℕ → ι → Arr S (tUnit A) (tUnit A))
      (r : ℕ → ι → Arr S X X),
      ∀ i j, ∑ k, zip (l i k) (r j k) =
        pair (aid (Alg.obj S (tUnit A))) (push (color (cell i j)) (push (place switch) f)) := by
  induction f using Alg.ind with
  | atom x a =>
    exact ⟨Unit,inferInstance,fun i _ => atom (single (Grid.row i) (x.row 0)) (aid (tUnit A)),
      fun j _ => atom (color (col j) (read tail x)) a,
      fun i j => by simp [aid_eq,color_cell_zip]⟩
  | add _ _ h g =>
    obtain ⟨ι,I,l,r,e⟩ := h
    obtain ⟨ν,N,l',r',e'⟩ := g
    exact ⟨ι ⊕ ν,inferInstance, fun i => Sum.elim (l i) (l' i),
      fun i => Sum.elim (r i) (r' i),
      fun i j => by rw [push_add,push_add,pair_add,← e,← e',Fintype.sum_sum_type]; rfl⟩

open Words

local notation "C" => Words Λ ℕ A

variable [Abel A] [Measured A] {ι : Type} [Fintype ι]

private theorem sum_rk (W : World A) (T : Env S W.B) {X Y : C}
    (f : ι → Mor X X) (g : ι → Mor Y Y) :
    T.rk W (∑ k, zip (strip (f k)) (strip (g k))) =
      T.rk W (strip (∑ k, f k ⊗ₐ g k)) := by
  refine T.rk_sq W (flatMul.app X Y) (flatMul.app X Y) ?_
  change _ = _ ≫ₐ flat.map _
  rw [AF.map_sum,Mor.sum_seq,Mor.seq_sum]
  exact Finset.sum_congr rfl (fun k _ => flatMul.natural (f k) (g k))

private theorem sum_rk_lift (W : World A) (T : Env S W.B) (v : Venue Λ ℕ A)
    (hv : ∀ ⦃X Y : C⦄ (f : Mor X Y), (len v.D).rk (v.i.map f) = T.rk W (strip f))
    {X Y : C} (f : ι → Mor X X) (g : ι → Mor Y Y) :
    (len v.D).rk (∑ k, v.i.map (f k) ⊗ₐ v.i.map (g k)) =
      T.rk W (∑ k, zip (strip (f k)) (strip (g k))) := by
  rw [sum_rk,← hv]
  refine rk_iso (v.i.mul X Y) (v.i.mul X Y) ?_
  rw [AF.map_sum,Mor.sum_seq,Mor.seq_sum]
  exact Finset.sum_congr rfl (fun k _ => v.i.mul_nat (f k) (g k))

omit [Tensor A] [Abel A] [Measured A] in
private theorem lift_batch {X : A} (f : ι → Arr S X X) :
    ∃ d : Degree ℕ, ∃ g : ι → Mor (atDeg Λ d X) (atDeg Λ d X),
      ∀ k, strip (g k) = f k := by
  obtain ⟨d,h⟩ := (eventually_all.mpr (fun k => large_lift (f k))).exists
  choose g hg using h
  exact ⟨d,g,hg⟩

private theorem no_ladder [TensorMeasured A] [QLinear A] [AllLengths A]
    [TensorLawAPI] [Law.LadderAPI] (hs : HasSeed A) (t : Test S A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ z, CleanLaw z → ¬ Law.IsLadder δ (fun i j : Fin n => rain t z i j) := by
  obtain ⟨B,hs⟩ := hs
  obtain ⟨κ,K,l,r,e⟩ := separate t.f
  choose dl l' el using fun i => lift_batch (l i)
  choose dr r' er using fun i => lift_batch (r i)
  obtain ⟨n,h⟩ := Law.LadderAPI.bound B κ hδ
  refine ⟨n,?_⟩
  rintro _ ⟨W,T,c,rfl⟩ bad
  obtain ⟨v,hv⟩ := c.venue
  let : AllLengths v.D := by
    constructor
    intro a ha
    obtain ⟨X,hx⟩ := width_all (A := A) (Λ := Λ) (κ := ℕ) a ha
    exact ⟨_,(v.size X).trans hx⟩
  have ll (i) : len v.D (v.i (atDeg Λ (dl i) (tUnit A))) = 1 := by rw [v.size]; simp
  have lr (i) : len v.D (v.i (atDeg Λ (dr i) t.obj)) = 1 := by rw [v.size]; simp
  let x (i) : Law.Probe v.D κ := ⟨_, (ll i).symm ▸ zero_lt_one, fun k => v.i.map (l' i k)⟩
  let y (i) : Law.Probe v.D κ := ⟨_, (lr i).symm ▸ zero_lt_one, fun k => v.i.map (r' i k)⟩

  have eqn (i j) : (x i).value (y j) = rain t (T.law W) i j := by
    unfold Law.Probe.value rain
    rw [show len v.D (x i).obj = 1 from ll i, show len v.D (y j).obj = 1 from lr j,
      mul_one,div_one,obs_project,T.obs_law W c.norm,Test.f_push,T.rk_push]
    change (len v.D).rk (∑ k, v.i.map (l' i k) ⊗ₐ v.i.map (r' j k)) = _
    rw [sum_rk_lift W T v hv]
    simp_rw [el,er]
    rw [e,T.rk_aid_pair,len_tUnit,one_mul,T.rk_push,Env.rk_place]
  apply h (hs.transport v.scales zero_lt_one) (fun i => x i) (fun i => y i)
  simp_rw [eqn]
  exact bad

open MeasureTheory

public theorem Shower.stable [TensorMeasured A] [QLinear A] [AllLengths A]
    [TensorLawAPI] [Law.LadderAPI] (d : Shower Λ A) (hs : HasSeed A) (t : Test S A) :
    GridSpectrum.Stable (d.grid t) := by
  intro δ hδ
  obtain ⟨n,h⟩ := no_ladder hs t hδ
  refine ⟨n,?_⟩
  rw [grid_apply]
  · refine measure_mono_null ?_ d.s.full
    exact fun z hz mem => h z (d.s.clean z mem)
      (fun i j k ij jk => hz i j k ij jk k.isLt)
  · simp_rw [Set.ofPred_forall]
    repeat' apply MeasurableSet.iInter; intro
    exact measurableSet_le (by fun_prop) (by fun_prop)

end OAI.Probability.Langlands.Amal
