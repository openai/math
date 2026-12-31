module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Root
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Roots
import OAI.ArithmeticGeometry.Langlands.AinfContact
import OAI.NumberTheory.Langlands.FinPlace.ContactBasic

/-!
# A block cluster crown and its roots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}
open ArithmeticIntersections
open scoped _root_.NumberField

namespace Patch

open ArithmeticGeometry.Langlands

variable (k : Patch F Z I) (α : Localizer p) (q : ℝ)
  (w : I → Gp p)

structure Crown : Prop extends (basin F α).Cluster q w where
  row : k.δ = (basin F α).row q
  distances i j :
    k.d i j = (basin F α).touch ((basin F α).proj (w i)) ((basin F α).proj (w j))
  anchor : ∃ g : F.G, ∀ i, F.localProj α (w i) = (k.g i)⁻¹ * g

private lemma embed_eq (x : F) :
    embed α F x = (basin F α).inc (F.rvEmb α x) := by
  unfold LExt.inc
  change _ = algebraMap _ _ (F.rvEmb α x : QpBar p)
  rw [F.val_rvEmb]
  rfl

private lemma placeNorm (F : GField) : PlaceNorm (bank F α) (embed α F) := by
  intro x
  rw [embed_eq,(basin F α).norm_inc]
  exact F.norm_rvEmb α x


variable {k α q w}

namespace Crown
variable (h : k.Crown α q w)
include h

lemma congr (i j : I) (y : 𝓞 F) :
    ‖Mixed.σ (embed α F) (k.g i) y - Mixed.σ (embed α F) (k.g j) y‖ < 1 := by
  refine ((placeNorm α F).le_displacement (k.g i)⁻¹ (k.g j)⁻¹ y).trans_lt ?_
  rw [FinPlace.displacement_lt_one]
  obtain ⟨g,hg⟩ := h.anchor
  have hi : w i * (w j)⁻¹ ∈ cut p q := mul_mem (h.cut i) (inv_mem (h.cut j))
  have hh := F.localProj_inertia α (AbsGal.upperPlus_le_inertia _ _ hi)
  rw [map_mul,map_inv,hg,hg,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at hh
  exact hh

lemma roots [LExt.Theory p] :
    ∃ d : basin F α, IsUnif d ∧ ∃ z, (∀ i, (basin F α).Root d (w i) (z i)) ∧
      ∃ π n, k.Roots (embed α F) z π n := by
  obtain ⟨g,hg⟩ := h.anchor
  obtain ⟨π,u⟩ := (placeNorm α F).uniform_conj g⁻¹
  let e := (bank F α).ramIdx ℚ
  let f (x : F) := F.rvEmb α (g⁻¹ x)
  have sigma (x : F) : (basin F α).inc (f x) = Fσ (embed α F) g⁻¹ x :=
    (embed_eq ..).symm
  have nf (x) : ‖f x‖ = ‖Fσ (embed α F) g⁻¹ x‖ := by rw [← sigma,LExt.norm_inc]

  have eq i (x : F) :
      (basin F α).inc ((basin F α).proj (w i) (f x)) =
        Mixed.σ (embed α F) (k.g i) x := by
    let t := (basin F α).proj (w i)
    have hy : F.rvInc α t (g⁻¹ x) = (k.g i)⁻¹ x := by
      rw [show F.rvInc α t = _ from local_eq F α (w i), hg i, ← AlgEquiv.mul_apply,mul_inv_cancel_right]
    have hx := F.rvEmb_rvInc α t (g⁻¹ x)
    rw [hy] at hx
    exact (congrArg (basin F α).inc hx.symm).trans (embed_eq ..).symm
  have nh i x :
      ‖Mixed.σ (embed α F) (k.g i) x‖ = ‖Fσ (embed α F) g⁻¹ x‖ := by
    rw [← eq,LExt.norm_inc,LExt.norm_act,nf]
  choose z hz using fun i => (basin F α).root_exists (f π) (w i)
  refine ⟨f π,?_,z,hz,π,e,⟨fun i => ?_,h.congr,fun i => ?_⟩⟩
  · unfold IsUnif
    rw [← ord_uniformizer (basin F α), ord_eq_ord,nf,u.norm,idx_eq,← Ram.height_one]
    exact Eq.symm ((basin F α).depth_unif (isUnif_uniformizer _))
  · refine ⟨u.pos,(nh ..).trans u.norm,fun x => ?_⟩
    rw [nh, nh]; exact u.maximal x
  · exact ((basin F α).root_eq (hz i)).trans (eq ..)

end Crown
end Patch

private lemma touch_of (K : LExt p) (g h : K.G) :
    K.touch g h = K.contact (h * g⁻¹) := by
  have he := Ram.contact_conj (K:=ℚ_[p.val]) (L:=K) g (g⁻¹*h)
  rw [mul_inv_cancel_left] at he
  unfold LExt.touch LExt.contact Ram.contactR
  rw [he]


namespace Patch

variable (k : Patch F Z I) (α : Localizer p) (q : ℝ) (s : Split S p.val)
  (m : Modulation S) (tag : S → Z)

def Halo : Prop :=
  ∃ g, m.b g ≠ 0 ∧ ∃ w, k.Crown α q w ∧ ∀ i, k.tag i = tag (s.loc α (w i) * g)

end Patch

namespace Leaf

variable {α : Localizer p} {c : I → Leaf F Z} {q : ℝ} {i : I}
  {J : Type} {f : J → I}

def Island.ring (h : Island α c) (q : ℝ) (i : I) (f : J → I) :=
  ((h.chart q ((basin F α).tail q)).bunch c i).patch (bank F α) (c ∘ f)

namespace Packed

variable (h : Packed α c q ((basin F α).tail q)) (hf : Tray (tight α c q i) f)

include hf
lemma crowned [LExt.Theory p] :
    ∃ w : J → Gp p, (h.ring q i f).Crown α q w ∧
      ∀ j, (basin F α).proj (w j) = arc α c i (f j) := by
  have ht := h.tray_arc hf
  have lifts j := ht.lands j
  simp_rw [← LExt.proj_cut] at lifts
  choose w hw ew using lifts
  change ∀ j, (basin F α).proj (w j) = arc α c i (f j) at ew
  have et : (basin F α).proj ∘ w = arc α c i ∘ f := funext ew
  refine ⟨w,⟨⟨hw,et ▸ ht.inj,?_⟩,rfl,?_,(c i).g,?_⟩,ew⟩
  · rw [et]
    exact Set.Subset.antisymm (Set.range_subset_iff.mpr ht.lands) (fun _ h => ht.surj _ h)
  · intro j k
    change d (bank F α) (c (f j)) (c (f k)) / scale (bank F α).p (c i).x = _
    have hj := (hf.lands j).1
    have hk := (hf.lands k).1
    rw [bank_eq,hj,(h.sea _ _).d_eq (hj.symm.trans hk),mul_div_cancel_left₀ _ (scale_pos ..).ne',
      touch_of,ew,ew,arc,arc,← (h.sea _ _).turn_inv,
      ← (h.sea _ _).turn_trans (h.sea _ _)]
  · intro j
    rw [← local_eq, ew, arc,(h.sea _ _).inc_turn]
    rfl

lemma halo [LExt.Theory p] {m : Modulation S} {tag : S → Z}
    (hp : Paint c m tag) (s : Split S p.val) :
    (h.ring q i f).Halo α q s m tag := by
  obtain ⟨g,hi⟩ := hp.seen i
  obtain ⟨w,hw,ew⟩ := h.crowned hf
  exact ⟨g,hp.occupied hi,w,hw,fun j => hp.paint
    (show (c (f j)).Shows _ from h.translate hi rfl (ew j))⟩

end Packed
end Leaf

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
