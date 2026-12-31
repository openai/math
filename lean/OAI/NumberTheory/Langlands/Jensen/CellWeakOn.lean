module

public import OAI.NumberTheory.Langlands.Jensen.WeakOn
public import OAI.NumberTheory.Langlands.Jensen.CellMarks
import OAI.NumberTheory.Langlands.CellInterp
import OAI.NumberTheory.Langlands.CellRdist

/-!
# d₁ closure of signed families on cells
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open CategoryTheory.Langlands

open Rack BLine Filter Set Topology LForm
open scoped Ac

universe u v
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] {U V : Set (BLine K)}
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [FBComplement C] [LMS.CompletionTheory.{u}]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A : Row (FB C)}
  {g : Gens (FB.system C) K} {i : Side}
  {x w : K → Cell L} {y : K → Cell M}

def CellWeakOn (U : Set (BLine K)) (g : Gens (FB.system C) K) (i : Side)
    (x : K → Cell L) : Prop :=
  BoxClosure rdist U (fun V => CellSignedOn V g i) x

lemma CellSignedOn.weak (hx : CellSignedOn U g i x) : CellWeakOn U g i x :=
  .of_rdist fun h => hx.mono h

namespace CellWeakOn

open Geometry.Langlands

lemma approx (hx : CellWeakOn U g i x) (b : Box K) (hb : b.set ⊆ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v, CellSignedOn b.set g i v ∧ ∀ z, pt z ∈ b.set → rdist (x z) (v z) ≤ ε :=
  BoxClosure.approx hx b hb ε hε

lemma signed (hx : CellWeakOn U g i x) (hr : RegOn U x) :
    CellSignedOn U g i x :=
  .of_approx_rdist hr hx.approx

lemma mono (hx : CellWeakOn U g i x) (h : V ⊆ U) :
    CellWeakOn V g i x :=
  BoxClosure.mono hx h

lemma congr (hx : CellWeakOn U g i x) (h : ∀ z, pt z ∈ U → x z = w z) :
    CellWeakOn U g i w :=
  BoxClosure.congr hx h

lemma const (a : Cell L) : CellWeakOn U g i (fun _ => a) :=
  (CellSignedOn.const _).weak

lemma of_approx_rdist
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, CellWeakOn b.set g i w ∧
      ∀ z, pt z ∈ b.set → rdist (x z) (w z) ≤ ε) :
    CellWeakOn U g i x :=
  .of_approx_triangle rdist_triangle h

lemma of_approx
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, CellWeakOn b.set g i w ∧
      ∀ z, pt z ∈ b.set → dist (x z) (w z) ≤ ε) :
    CellWeakOn U g i x :=
  .of_approx_dist h

lemma sup (hx : CellWeakOn U g .pos x) (hw : CellWeakOn U g .pos w) :
    CellWeakOn U g .pos (fun z => x z ⊔ w z) :=
  hx.map₂ hw (· ⊔ ·) (fun _ _ _ hu hv => hu.sup hv) BoxClosure.rdist_sup_le

lemma inf (hx : CellWeakOn U g .neg x) (hw : CellWeakOn U g .neg w) :
    CellWeakOn U g .neg (fun z => x z ⊓ w z) :=
  hx.map₂ hw (· ⊓ ·) (fun _ _ _ hu hv => hu.inf hv) BoxClosure.rdist_inf_le


lemma sum (hx : CellWeakOn U g i x) (hy : CellWeakOn U g i y) :
    CellWeakOn U g i (fun z => Cell.sum (x z) (y z)) :=
  hx.map₂ hy Cell.sum (fun _ _ _ hu hv => hu.sum hv) (fun _ _ _ _ => (Cell.rdist_sum ..).le)

lemma tensor (hx : CellWeakOn U g i x) (hy : CellWeakOn U g i y) :
    CellWeakOn U g i (fun z => Cell.tensor (x z) (y z)) :=
  let ⟨_,hc,lip⟩ := Cell.exists_rdist_tensor L M
  hx.map₂_mul hy Cell.tensor (fun _ _ _ hu hv => hu.tensor hv) hc lip

lemma reframe (hx : CellWeakOn U g i x) (e : IsoA P Q) :
    CellWeakOn U g i (fun z => Cell.reframe e (x z)) :=
  hx.map (fun _ => Cell.reframe e) (fun _ _ hu => hu.reframe e) (by simp)

lemma rebase (hx : CellWeakOn U g i x) {N : LForm P} (s : EBT.Same (Finish.mk L) (Finish.mk N)) :
    CellWeakOn U g i (fun z => EBT.Cell.rebase s (x z)) :=
  hx.map (fun _ => EBT.Cell.rebase s) (fun _ _ hu => hu.rebase s) (by simp)

lemma project (hx : CellWeakOn U g .pos x) {f : Mor P Q} (hf : f.Epic) :
    CellWeakOn U g .pos (fun z => Cell.project hf (x z)) :=
  hx.map (fun _ => Cell.project hf) (fun _ _ hu => hu.project hf)
    (fun _ => Cell.rdist_project hf)

lemma restrict (hx : CellWeakOn U g .neg x) {f : Mor Q P} (hf : f.Monic) :
    CellWeakOn U g .neg (fun z => Cell.restrict hf (x z)) :=
  hx.map (fun _ => Cell.restrict hf) (fun _ _ hu => hu.restrict hf)
    (fun _ => Cell.rdist_restrict hf)

variable [IsAlgClosed K]

lemma shift (hx : CellWeakOn U g i x) {f} (hf : HarmOn U f) :
    CellWeakOn U g i (fun z => BT.shift (x z) (f z)) :=
  hx.map (fun z s => BT.shift s (f z)) (fun h _ hu => hu.shift (hf.mono h)) (by simp)

lemma cont_rdist (hx : CellWeakOn U g i x) (hU : IsOpen U)
    (z : K) (hz : pt z ∈ U) :
    Tendsto (fun t => rdist (x t) (x z)) (𝓝 z) (𝓝 0) :=
  BoxClosure.cont_rdist hx hU (fun h => h.reg) hz

lemma signed_of_bounded (hx : CellWeakOn U g i x) (hU : IsOpen U)
    (hb : ∀ p ∈ U, ∃ a b, ∀ᶠ z in p.cn, x z ∈ Icc a b) :
    CellSignedOn U g i x :=
  hx.signed (BoxClosure.reg_of_cont_rdist (hx.cont_rdist hU) hb)

variable [CompleteSpace K] [NatTransferWorks.{u,v}]

lemma rank (hx : CellWeakOn U g .pos x) (hU : IsOpen U) (hg : On (FB.system C) U g) :
    WPSHOn U (fun z => rk (x z)) :=
  BoxClosure.wpsh hU <| hx.map (fun _ => rk)
    (fun h _ hu => (hu.mono interior_subset).rank isOpen_interior
      (hg.mono (interior_subset.trans h)))
    (fun _ => abs_rk_sub_le_rdist)

lemma neg_rank (hx : CellWeakOn U g .neg x) (hU : IsOpen U) (hg : On (FB.system C) U g) :
    WPSHOn U (fun z => -rk (x z)) :=
  BoxClosure.wpsh hU <| hx.map (fun _ s => -rk s)
    (fun h _ hu => (hu.mono interior_subset).neg_rank isOpen_interior
      (hg.mono (interior_subset.trans h)))
    (fun _ s t => by rw [neg_sub_neg, abs_sub_comm]; exact abs_rk_sub_le_rdist s t)

lemma gap (hx : CellWeakOn U g .pos x) (hw : CellWeakOn U g .neg w)
    (hU : IsOpen U) (hg : On (FB.system C) U g) :
    WPSHOn U (fun z => gap (x z) (w z)) :=
  BoxClosure.wpsh hU <| hx.map₂ hw Langlands.gap
    (fun h _ _ hu hv => (hu.mono interior_subset).gap (hv.mono interior_subset) isOpen_interior
      (hg.mono (interior_subset.trans h)))
    BoxClosure.gap_le

end CellWeakOn

variable {u : K → FB.system C A}

lemma CellWeakOn.coord (hx : CellWeakOn U g i x) (a : L.Coord A) :
    WeakOn (FB.system C) U g i (fun z => a.place.symm (x z)) :=
  hx.map_mul (fun _ => a.place.symm) (fun _ _ hu => hu.coord a)
    (inv_pos.mpr A.dim_pos) (fun _ s t => by
      rw [le_inv_mul_iff₀ A.dim_pos, rdist, mul_add, ← a.gap_place, ← a.gap_place]
      simp [rdist])

lemma WeakOn.place (hu : WeakOn (FB.system C) U g i u) (a : L.Coord A) :
    CellWeakOn U g i (fun z => a.place (u z)) :=
  hu.map_mul (fun _ => a.place)
    (fun _ _ hv => (cellSignedOn_coord a).mpr (by simpa using hv))
    A.dim_pos (fun _ s t => by simp [rdist, a.gap_place, mul_add])

lemma cellWeakOn_coord (a : L.Coord A) :
    CellWeakOn U g i x ↔ WeakOn (FB.system C) U g i (fun z => a.place.symm (x z)) :=
  ⟨fun hx => hx.coord a, fun hu => by simpa using hu.place a⟩

lemma cellWeakOn_asCell :
    CellWeakOn U g i (fun z => A.asCell (u z)) ↔ WeakOn (FB.system C) U g i u := by
  rw [cellWeakOn_coord (baseCoord A)]
  simp [← place_baseCoord]

lemma WeakOn.asCell (hu : WeakOn (FB.system C) U g i u) :
    CellWeakOn U g i (fun z => A.asCell (u z)) :=
  cellWeakOn_asCell.mpr hu

end OAI.NumberTheory.Langlands.Jensen
