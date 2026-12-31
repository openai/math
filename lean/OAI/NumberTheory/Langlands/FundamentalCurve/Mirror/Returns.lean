module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Fragments
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Harvest

/-! Return on investment through a skylift. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

open Finset

omit [∀ i, LinearOrder (κ i)] in
lemma pool {Λ : Type} [Fintype Λ] [DecidableEq Λ] (r : ∀ i, κ i → Λ)
    (f : Λ → ∀ i, κ i → ℝ) (g : Λ → ℝ)
    (h : ∀ l, Tendsto (fun i => ∑ k with r i k = l, f l i k) U.f (𝓝 (g l))) :
    Tendsto (fun i => ∑ k, f (r i k) i k) U.f (𝓝 (∑ l, g l)) := by
  refine (tendsto_finsetSum _ (fun l _ => h l)).congr (fun i => ?_)
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

namespace Skylift

open Tray

variable {X : I → C} {A : D}
variable (s : Skylift h κ X A)
variable {Λ : Type} (r : ∀ i, κ i → Λ)


def block (i k) := rk ((s.gr i).split.block k)

lemma weights [Fintype Λ] (f : Λ → ℝ) :
    Tendsto (fun i => ∑ k, f (r i k) * s.block i k) U.f
      (𝓝 (∑ l, f l * len D (s.cell r l).obj)) := by
  classical
  refine pool r (fun l i k => f l * s.block i k) _ (fun l => ?_)
  simp only [←mul_sum]
  refine Tendsto.const_mul _ ?_
  rw [cell,Split.block,part]
  refine (s.p.rk_cut _).congr (fun i => ?_)
  rw [show r i ⁻¹' {l} = ↑({k | r i k = l} : Finset _) from by ext; simp]
  exact (s.gr i).split.len_part_finset (len C) _


lemma ret [DecidableEq Λ] {Y : I → C} {B : D} (t : Skylift h κ Y B)
    (f : ∀ i, Mor (s.via i) (t.via i)) (hf : ∀ i, (f i).Blockwise (s.gr i).split (t.gr i).split)
    (l) (u) :
    Tendsto (fun i => ∑ k with r i k = l, rk ((f i).push (((s.gr i).cut k).push (u i))))
      U.f (𝓝 (rk ((s.p.map t.p f).push (s.land u ⊓ s.cell r l)))) := by
  rw [cell,Split.block,part,land,←Pivot.cut_inf,←Pivot.cut_push]
  refine (t.p.rk_cut _).congr (fun i => ?_)
  have h := (s.gr i).stable_grSub (u i)
  have j : (t.gr i).split.Stable ((f i).push ((s.gr i).grSub (u i))) :=
    (hf i).asRel.stable_push h
  rw [←(hf i).part_push h,
    show r i ⁻¹' {l} = ↑({k | r i k = l} : Finset _) from by ext; simp,
    Sb.rk_eq,j.len_part_finset]
  refine sum_congr rfl fun k _ => ?_
  rw [Split.block,(hf i).part_push h,←Split.block,Grading.grSub_inf_block]
  rfl

variable {σ J K : Type} [Fintype J] [Fintype K]
variable (T : ∀ i, Tape σ (X i)) (e : J → σ)

lemma map_row (k : K) : (s.list K).p.map s.p (fun _ => row _ k) = row A k :=
  s.p.map_col_proj _ _

lemma map_sel (m : K → J) :
    (s.list J).p.map (s.list K).p (fun _ => sel _ m) = sel A m := by
  apply (Col.copies K A).ext_in
  intro k
  simp only [sel,stack,Pack.lift_proj]
  change _ ≫ₐ row A k = _
  rw [←s.map_row,Pivot.map_seq,←s.map_row]
  simp [row]


lemma gain_one [DecidableEq Λ] (l) (m : K → J) :
    Tendsto (fun i => ∑ k with r i k = l, Harvest.gain (s.gr i) (samples T e i) k m)
      U.f (𝓝 ((len D).rk (stack (fun j => (s.piece r T l).val e (m j))))) := by
  have h := (s.list J).ret r (s.list K) (fun i => sel _ m)
    (fun i => (Harvest.maps_sel (s.gr i) m).blockwise) l (samples T e)
  let v := (s.piece r T l).cut e
  have eq : stack (fun j => (s.piece r T l).val e (m j)) = v.incl ≫ₐ sel _ m :=
    Mor.ext fun _ => Tray.ext (by simp [Snap.val,v,row])
  rw [map_sel] at h
  convert h using 2
  · rfl
  rw [eq]
  change rk (v.incl ≫ₐ sel _ m).range =
    rk ((sel A m).push ((s.total T).cut e ⊓ _))
  rw [← push_piece,←Mor.seq_push,par_sel,Mor.seq_push,Sb.rk_eq,Sb.rk_eq,
    (len D).sb_push_monic (par_monic (s.cell r l).incl_monic),Mor.range_seq,Sb.range_incl]


lemma returns [Fintype Λ] {K : Λ → Type} [∀ l, Fintype (K l)] (m : ∀ l, K l → J) :
    Tendsto (fun i => ∑ k, Harvest.gain (s.gr i) (samples T e i) k (m (r i k)))
      U.f (𝓝 (∑ l, (len D).rk (stack (fun j => (s.piece r T l).val e (m l j))))) := by
  classical
  exact pool r (fun l i k => Harvest.gain (s.gr i) (samples T e i) k (m l)) _
    (fun l => s.gain_one r T e l (m l))

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
