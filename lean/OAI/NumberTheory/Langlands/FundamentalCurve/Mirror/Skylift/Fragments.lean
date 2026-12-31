module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tray
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Snap

/-! Snapshots of sequences of tapes, graded then pivoted. -/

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

namespace Skylift

open Tray

variable {X : I → C} {A : D}
variable (s : Skylift h κ X A)
variable {Λ : Type} (r : ∀ i, κ i → Λ)

abbrev cell (l : Λ) := (s.split r).block l

variable {σ : Type} {J K : Type} [Fintype J] [Fintype K]

def samples (T : ∀ i, Tape σ (X i)) (e : J → σ) (i) := sample (T i) e

def total (T : ∀ i, Tape σ (X i)) : Snap σ A where
  cut {J} _ e := (s.list J).land (samples T e)

def piece (T : ∀ i, Tape σ (X i)) (l : Λ) : Snap σ (s.cell r l).obj where
  cut {J} _ e := (parallel J (s.cell r l).incl).pull ((s.total T).cut e)

lemma vote (T : ∀ i, Tape σ (X i)) (l : Λ) (e : J → σ) (y) :
    (s.piece r T l).vote e y ↔ (s.total T).vote e (fun j => (s.cell r l).incl (y j)) := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨parallel J (s.cell r l).incl z,hz, fun j => (row_par ..).trans (congrArg _ (h j))⟩
  · rintro ⟨z,hz,h⟩
    refine ⟨arr y,show parallel J (s.cell r l).incl (arr y) ∈ (s.total T).cut e from ?_,row_arr y⟩
    convert hz; exact Tray.ext (by simp; exact fun j => (h j).symm)


lemma good (T : ∀ i, Tape σ (X i)) (l : Λ) (y) :
    (s.piece r T l).good y ↔ (s.total T).good (fun j => (s.cell r l).incl (y j)) :=
  ⟨fun h _ _ e => (s.vote ..).mp (h e),fun h _ _ e => (s.vote ..).mpr (h e)⟩

lemma cell_row (l : Λ) :
    (parallel J (s.cell r l).incl).range = (s.list J).cell r l := by
  ext x
  rw [mem_par]
  simp only [Sb.range_incl,cell,Split.block,Split.mem_part]
  have e j := ((s.goes_row (J:=J) j).blockwise r).apply {l} x
  change ∀ j, row A j _ = _ at e
  simp_rw [←e]
  exact ⟨Tray.ext,fun h j => congrArg _ h⟩

lemma push_piece (T : ∀ i, Tape σ (X i)) (l : Λ) (e : J → σ) :
    (parallel J (s.cell r l).incl).push ((s.piece r T l).cut e) =
      (s.total T).cut e ⊓ (s.list J).cell r l := by
  simp [piece,Mor.push_pull,cell_row]

variable [Fintype Λ]

lemma assemble (T : ∀ i, Tape σ (X i)) (e : J → σ) :
    Finset.univ.sup (fun l => (parallel J (s.cell r l).incl).push ((s.piece r T l).cut e)) =
      (s.total T).cut e := by
  simp only [push_piece]
  exact ((s.list J).stable r _).sup_block


lemma cost_pieces (T : ∀ i, Tape σ (X i)) (e : J → σ) :
    Tendsto (fun i => rk (sample (T i) e)) U.f
      (𝓝 (∑ l, rk ((s.piece r T l).cut e))) := by
  have eq l : rk ((s.piece r T l).cut e) = rk ((s.total T).cut e ⊓ (s.list J).cell r l) := by
    rw [←push_piece]
    exact ((len D).sb_push_monic (par_monic (s.cell r l).incl_monic) _).symm
  simp only [eq]
  erw [show (∑ l, _) = rk ((s.total T).cut e) from
    (((s.list J).stable r (samples T e)).len_eq (len D)).symm]
  exact (s.list J).cost _

lemma cost_cells :
    Tendsto (fun i => len C (X i)) U.f (𝓝 (∑ l, len D (s.cell r l).obj)) :=
  (s.split r).len_eq (len D) ▸ s.cost_top

omit [Fintype Λ]

lemma goes_sel (m : K → J) :
    (s.list J).Goes (s.list K) (fun _ => sel _ m) (sel A m) :=
  (s.list J).goes_lift s fun j => s.goes_row (m j)

lemma valid (T : ∀ i, Tape σ (X i)) : (s.total T).Valid := by
  rintro J K _ _ e y ⟨x,hx,h⟩ m
  refine ⟨sel A m x,(s.goes_sel m).sends (fun i _ hz => ?_) hx,
    fun k => (row_sel ..).trans (h (m k))⟩
  unfold samples
  rw [←thin]
  exact ⟨_,hz,rfl⟩

lemma piece_valid (T : ∀ i, Tape σ (X i)) (l) : (s.piece r T l).Valid := by
  simp only [Snap.Valid,vote]
  exact fun h m => s.valid T h m

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
