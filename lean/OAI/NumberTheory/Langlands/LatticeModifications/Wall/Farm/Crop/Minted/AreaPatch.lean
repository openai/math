module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Area
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.ECy.ClipPush

/-!
# The patch of a crop
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm.Crop.Minted

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {M : Farm O} {d : ℕ}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable {θ : M.Current d} {μ : O.Tax}

variable {C : M.Crop} (h : C.Minted d θ μ)
include h

lemma fresh : M.special.gd.Fresh := h.fertile.stage.fresh h.valid.fresh

def atRow (i : C.ι) : M.special.space.Pt := (h.top i).choose

lemma at_center (i) : ptMap M.spIncl (h.atRow i) = (C.row i).center := (h.top i).choose_spec.1

lemma at_dim (i) : HasDim (h.atRow i) (O.fdim d) := (h.top i).choose_spec.2

lemma at_eq {i x} : h.atRow i = x ↔ ptMap M.spIncl x = (C.row i).center := by
  rw [← h.at_center, h.fertile.inj.eq_iff, eq_comm]

lemma at_le {i x} : h.atRow i ≤ x ↔ (C.row i).center ⤳ ptMap M.spIncl x := by
  rw [← h.at_center]; exact h.fertile.le_iff.symm

lemma at_min (i) : IsMin (h.atRow i) :=
  Cup.top_min h.fertile.spdim (h.at_dim i)

lemma at_inj : Function.Injective h.atRow :=
  fun _ j e => (h.covers _ (h.at_dim j)).unique (h.at_eq.mp e) (h.at_center j)

variable [ChartDimAPI R.k]

lemma at_component (i) :
    closure {h.atRow i} ∈ irreducibleComponents _ :=
  have := h.fertile.stage.charted.quasiSober
  pt_isMin_iff.mp (h.at_min i)

lemma gather_exists (I : Finset C.ι) : ∃ s, C.Gathers I s := by
  let s : M.special.gd.Pixel :=
    { set := ⋃ i : I, closure {h.atRow i}
      closed := isClosed_iUnion_of_finite fun _ => isClosed_closure
      stable := GD.Stable.iUnion fun _ => Cup.stable_of_imp
        (h.fresh.stable_component h.fertile.stage.charted (h.at_component _)) }
  refine ⟨s, fun x => ?_⟩
  simp only [s, Set.mem_iUnion, Subtype.exists, exists_prop, ← pt_le_iff, h.at_le]

variable {I : Finset C.ι} {s : M.special.gd.Pixel}

lemma marks (hg : C.Gathers I s) : C.Marks I s := by
  intro i x e
  obtain rfl := h.at_eq.mpr e
  rw [hg]
  refine ⟨fun hi => ⟨i,hi,h.at_le.mp le_rfl⟩, ?_⟩
  rintro ⟨j,hj,le⟩
  have := h.fertile.stage.charted.t0
  have ge := h.at_le.mpr le
  exact h.at_inj (ge.antisymm (h.at_min i ge)) ▸ hj

variable [ECyAPI R.k] [Cup.API R.k]

lemma hasArea (hm : C.Marks I s) : C.Area I s d θ μ := by
  have hx := h.fertile.stage.charted
  have dx := h.fertile.spdim
  have u := Cup.stage_red hx h.fresh.toAiry s.closed s.stable
  have a := Cup.cart_red hx h.fresh.toAiry s.closed s.stable
  have hc := hx.red_closed s.closed
  have dy := u.charted.dimLE_immersion hx (ChartDimAPI.closed_immersion hc) dx
  have eq : ECy.push s.inc (M.slice d θ s) = ECy.clip s.set (M.deposit d θ) :=
    (ECy.clip_range hx u.charted hc dx _).symm.trans (congrArg (ECy.clip · _) s.range)
  refine ⟨hm, u.comp h.fertile.stage, a, dy, h.deposited.part hx u.charted hc dx, ?_, ?_⟩
  · intro x mem hd
    rw [eq, ECy.coeff_clip hx dx _ _ _ hd, ite_eq_left mem]
  · intro ls hl
    rw [h.cost _ hl _ _ hm, ← eq]
    exact congrArg (· / _) (h.valid.laws.push h.fertile.stage dx u.charted dy
      u.proper s.map a (h.fertile.port_list _) _)

lemma hasPatch (hg : C.Gathers I s) : C.Patch I s d θ μ := by
  have a := h.hasArea (h.marks hg)
  refine ⟨a,hg,?_,?_⟩
  · intro x mem
    obtain ⟨i,hi,le⟩ := (hg x).mp mem
    exact ⟨_,h.at_component i,pt_le_iff.mp (h.at_le.mpr le),
      fun y hy => (hg y).mpr ⟨i,hi,h.at_le.mp (pt_le_iff.mpr hy)⟩⟩
  · intro x hx
    have := a.stage.charted.t0
    obtain ⟨i,hi,le⟩ := (hg _).mp (s.mem x)
    obtain ⟨y,ey⟩ := s.range.ge ((a.marks _ _ (h.at_center i)).mp hi)
    have hc := h.fertile.stage.charted.red_closed s.closed
    have l : y ≤ x := hc.pt.isInducing.specializes_iff.mp (ey.symm ▸ h.at_le.mpr le)
    rw [← l.antisymm (hx l)]
    exact a.stage.charted.lift_hasDim h.fertile.stage.charted s.inc a.dim y (ey.symm ▸ h.at_dim i)

end Farm.Crop.Minted
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
