module

public import OAI.NumberTheory.Langlands.Jensen.BoxClosure
public import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# d₁ closure of positive and negative families

For the optional extension in Paper 1, line 2989,
uniform limits on boxes in d₁ within a fixed d₂ component.
Not necessarily bounded in d₂ anymore. In case of d₂
regularity one can promote back to signed, so this is a
conservative extension.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open Rack BLine Filter Set Topology

universe u v
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] {U V : Set (BLine K)}
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {g : Gens S K} {i : Side}
  {x w : K → S A} {y : K → S B}

def WeakOn (S : LMS C) (U : Set (BLine K)) (g : Gens S K) (i : Side)
    (x : K → S A) : Prop :=
  BoxClosure rdist U (fun V => SignedOn S V g i) x

lemma SignedOn.weak (hx : SignedOn S U g i x) : WeakOn S U g i x :=
  .of_rdist fun h => hx.mono h

namespace WeakOn

lemma approx (hx : WeakOn S U g i x) (b : Box K) (hb : b.set ⊆ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v, SignedOn S b.set g i v ∧ ∀ z, pt z ∈ b.set → rdist (x z) (v z) ≤ ε :=
  BoxClosure.approx hx b hb ε hε

lemma signed (hx : WeakOn S U g i x) (hr : RegOn U x) :
    SignedOn S U g i x :=
  .of_approx_rdist hr hx.approx

lemma mono (hx : WeakOn S U g i x) (h : V ⊆ U) :
    WeakOn S V g i x :=
  BoxClosure.mono hx h

lemma congr (hx : WeakOn S U g i x) (h : ∀ z, pt z ∈ U → x z = w z) :
    WeakOn S U g i w :=
  BoxClosure.congr hx h

lemma const (a : S A) : WeakOn S U g i (fun _ => a) :=
  (SignedOn.const _).weak

lemma of_approx_rdist
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, WeakOn S b.set g i w ∧
      ∀ z, pt z ∈ b.set → rdist (x z) (w z) ≤ ε) :
    WeakOn S U g i x :=
  .of_approx_triangle rdist_triangle h

lemma of_approx
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, WeakOn S b.set g i w ∧
      ∀ z, pt z ∈ b.set → dist (x z) (w z) ≤ ε) :
    WeakOn S U g i x :=
  .of_approx_dist h

lemma sup (hx : WeakOn S U g .pos x) (hw : WeakOn S U g .pos w) :
    WeakOn S U g .pos (fun z => x z ⊔ w z) :=
  hx.map₂ hw (· ⊔ ·) (fun _ _ _ hu hv => hu.sup hv) BoxClosure.rdist_sup_le

lemma inf (hx : WeakOn S U g .neg x) (hw : WeakOn S U g .neg w) :
    WeakOn S U g .neg (fun z => x z ⊓ w z) :=
  hx.map₂ hw (· ⊓ ·) (fun _ _ _ hu hv => hu.inf hv) BoxClosure.rdist_inf_le

lemma act (hx : WeakOn S U g i x) (e : A.Iso B) :
    WeakOn S U g i (fun z => S.act e (x z)) :=
  hx.map (fun _ => S.act e) (fun _ _ hu => hu.act e) (by simp [rdist])

lemma mul (hx : WeakOn S U g i x) (hy : WeakOn S U g i y) :
    WeakOn S U g i (fun z => S.mul (x z) (y z)) :=
  hx.map₂ hy S.mul (fun _ _ _ hu hv => hu.mul hv) (fun s s' t t' => by
    simpa [rdist] using rdist_triangle (S.mul s t) (S.mul s' t) (S.mul s' t'))

lemma sum (hx : WeakOn S U g i x) (a : A.Same B) (hy : WeakOn S U g i y) :
    WeakOn S U g i (fun z => S.sum a (x z) (y z)) :=
  hx.map₂ hy (S.sum a) (fun _ _ _ hu hv => hu.sum a hv) (fun s s' t t' => by
    rw [← mul_le_mul_iff_right₀ a.sum.dim_pos]
    conv_lhs => rw [rdist, mul_add, S.gap_sum, S.gap_sum, add_add_add_comm, ← mul_add, ← mul_add]
    rw [Row.dim_sum, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (rdist_nonneg ..)) A.dim_pos.le)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (rdist_nonneg ..)) B.dim_pos.le))

variable [IsAlgClosed K]

lemma shift (hx : WeakOn S U g i x) {f} (hf : HarmOn U f) :
    WeakOn S U g i (fun z => BT.shift (x z) (f z)) :=
  hx.map (fun z s => BT.shift s (f z)) (fun h _ hu => hu.shift (hf.mono h)) (by simp)

lemma cont_rdist (hx : WeakOn S U g i x) (hU : IsOpen U)
    (z : K) (hz : pt z ∈ U) :
    Tendsto (fun t => rdist (x t) (x z)) (𝓝 z) (𝓝 0) :=
  BoxClosure.cont_rdist hx hU (fun h => h.reg) hz

lemma signed_of_bounded (hx : WeakOn S U g i x) (hU : IsOpen U)
    (hb : ∀ p ∈ U, ∃ a b, ∀ᶠ z in p.cn, x z ∈ Icc a b) :
    SignedOn S U g i x :=
  hx.signed (BoxClosure.reg_of_cont_rdist (hx.cont_rdist hU) hb)

variable [CompleteSpace K] [NatTransferWorks.{u,v}]

lemma rank (hx : WeakOn S U g .pos x) (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => rk (x z)) :=
  BoxClosure.wpsh hU <| hx.map (fun _ => rk)
    (fun h _ hu => (hu.mono interior_subset).rank isOpen_interior
      (hg.mono (interior_subset.trans h)))
    (fun _ => abs_rk_sub_le_rdist)

lemma neg_rank (hx : WeakOn S U g .neg x) (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => -rk (x z)) :=
  BoxClosure.wpsh hU <| hx.map (fun _ s => -rk s)
    (fun h _ hu => (hu.mono interior_subset).neg_rank isOpen_interior
      (hg.mono (interior_subset.trans h)))
    (fun _ s t => by rw [neg_sub_neg, abs_sub_comm]; exact abs_rk_sub_le_rdist s t)

lemma gap (hx : WeakOn S U g .pos x) (hw : WeakOn S U g .neg w)
    (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => gap (x z) (w z)) :=
  BoxClosure.wpsh hU <| hx.map₂ hw Langlands.gap
    (fun h _ _ hu hv => (hu.mono interior_subset).gap (hv.mono interior_subset) isOpen_interior
      (hg.mono (interior_subset.trans h)))
    BoxClosure.gap_le

end WeakOn

end OAI.NumberTheory.Langlands.Jensen
