module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Test

/-!
# Ordering the connector

We consider both orders of connector. Convert each to a common
system (`frame`) plus readings of Y and Y+Z at two profiles,
interchanged between orders. Uses preheating and supply to
restore readings off the slit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set Filter Topology Bose Tensor

set_option autoImplicit false

abbrev Triple (F : Type) := (F × F) × F

namespace Triple

variable {F : Type}

def left (t : Triple F) := t.1.1
def right (t : Triple F) := t.1.2
def last (t : Triple F) := t.2

end Triple

namespace Stencil.Rig

variable {J : Job} {P : Stencil J} (g : Rig P)

open Triple

variable {K F : Type} [Field K] [Fintype F]
  (b : ℝ) (v : F → K)

/-- Connector charge, given the two pad labels to observe on
bottom and top. -/
def charge (p : Price Space K) (k k' : Triple F → F) :=
  bill p totalBack (g.ports b v 0 left right *
    (burst g.base g.sky 0 b v k * burst g.base g.sky g.σ b v k'))

def Y : Triple F → K := v ∘ last

def Z (J : Job) (v : F → K) : Triple F → K := product J v left right

/-- Common readings for interpolation. -/
def frame := g.payload b v left right * g.plate g.base last

/-- Price in the frame. -/
def quotePad (p : Price Space K) (m n : Lens Space) :=
  bill p totalBack (g.frame b v * m.sheet b (Y v) * n.sheet b (Z J v + Y v))

def discrepancy (J : Job) (v : F → K) (k : Triple F → F) :=
  Z J v + Y v - v ∘ k


/-- Small residue error on shear. -/
structure Accurate (v : F → K) (k : Triple F → F) (τ : Tariff K) (b : ℝ) : Prop where
  integral : ∀ t, τ.charge (v t) ≤ 0
  small : ∀ i, τ.charge (discrepancy J v k i) ≤ ↑(-(g.a * P.top)/b)
  sep : ∀ i j, left i = left j → right i = right j → k i = k j → i = j

def phase (d : ℝ) (z : Space) := d * z.fst + g.sky z.snd
def level (d z) := max (g.phase d z) (g.shelf z)

lemma level_zero : g.level 0 = g.untilted := by
  funext z
  rw [level,phase,zero_mul,zero_add]
  rfl

variable {b v} {p : Price Space K} {τ : Tariff K}
  (H : ReadLaw p τ b (totalBack (L := Triple F)))
include H

variable [ChordAPI]

lemma pad_del (d) (k : Triple F → F) :
    Under p totalBack 1 (burst g.base g.sky d b v k) :=
  (H.labels_del _ _).del_mul (H.upgrade_del (single_upgrade g.sky_in d) _)

lemma pad_read (d) (k : Triple F → F) (hv : ∀ t, τ.charge (v t) ≤ 0) :
    Reads p b totalBack (burst g.base g.sky d b v k) (v ∘ k) (g.phase d) := by
  apply H.upgrade_read (single_upgrade g.sky_in d)
  simpa using mapped_label_read H (AlgHom.id K _) hv g.base d k

omit [ChordAPI] in
lemma warm_site (s) (r : Triple F → F) {d} (hd : d = 0 ∨ d = g.σ)
    (z) (hz : z ∈ g.base.sites d) :
    Free p totalBack (g.warm b v s r) (label z r) := by
  have a := H.label_mem (t := (g.body s).sites d)
    (Finset.image_subset_image (g.base_sub s) hz) r
  rw [warm,plate]
  rcases hd with rfl|rfl
  · exact (a.right _).right _
  · exact (a.left _).right _

omit [ChordAPI] in
lemma relabel {k} (ha : g.Accurate v k τ b)
    {d} (hd : d = 0 ∨ d = g.σ) (x)
    {I : Type} [Finite I] (r : Triple F → I) :
    Free p totalBack (g.payload b v left right * (x * burst g.base g.sky d b v k))
      (labels (g.base.sites d) r) := by
  apply H.labels_iff.mpr
  intro z hz
  let f (j : Option Bool) := j.elim k (fun q => if q then left else right)
  refine H.label_compute' f ?_ r (fun i j e =>
    congrArg r (ha.sep i j (e (some true)) (e (some false)) (e none)))
  rintro (_|(_|_))
  · exact (((H.label_mem hz k).right _).left _).left _
  · exact ((g.warm_site H _ right hd z hz).left _).right _
  · exact ((g.warm_site H _ left hd z hz).right _).right _


variable {k : Triple F → F} (ha : g.Accurate v k τ b)
include ha

lemma read_shift {d} (hd : d = 0 ∨ d = g.σ) (x) :
    Reads p b totalBack (g.payload b v left right * (x * burst g.base g.sky d b v k))
      (Z J v + Y v) (g.phase d) := by
  have err := H.labels_read (g.base.sites_nonempty d) (g.relabel H ha hd x id)
    _ (fun _ _ e => congrArg _ e) _ ha.small
  have rd := g.pad_read H d k ha.integral
  rw [← sub_add_cancel (Z J v + Y v) (v ∘ k)]
  refine H.add' (H.mono err rd.pl ?_) ((rd.left _).left _)
  intro z
  dsimp only
  rw [g.base.supp_sites]
  exact (add_le_add le_rfl (g.sky_top z.snd)).trans_eq (add_assoc ..).symm

lemma endpoint {d e} (ord : (d = 0 ∧ e = g.σ) ∨ (d = g.σ ∧ e = 0))
    {m n : Lens Space}
    (hm : m.Upgrade g.common (g.level d))
    (hn : n.Upgrade g.common (g.level e)) :
    g.quotePad b v p m n ≤ bill p totalBack
      (g.ports b v 0 left right * (burst g.base g.sky d b v last * burst g.base g.sky e b v k))
      + g.totalFreight b := by
  let a := burst g.base g.sky d b v last
  let c := burst g.base g.sky e b v k
  let x := g.payload b v left right * (a * c)
  have edge : e = 0 ∨ e = g.σ := ord.symm.imp And.right And.right
  have plate : Free p totalBack x (g.plate g.base last) := by
    have d0 : Free p totalBack x (labels (g.base.sites d) last) :=
      (((H.labels_self _ _).right _).right _).left _
    have e0 := g.relabel H ha edge a last
    rcases ord with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact d0.mul e0
    · exact e0.mul d0
  have z : Reads p b totalBack x (Z J v) g.shelf :=
    (g.read_product H ha.integral _ _).right _
  have y : Reads p b totalBack x (Y v) (g.phase d) :=
    ((g.pad_read H d last ha.integral).right _).left _
  have y' := g.read_shift H ha edge a

  have low : Reads p b totalBack x (Y v) g.shelf := by
    have t := H.add (H.neg z) y'
    rw [neg_add_cancel_left] at t
    refine H.mono (H.max y t) g.pl_shelf fun u => ?_
    dsimp only
    rw [max_min_distrib_left]
    refine le_min (le_max_right ..) ((g.shelf_le u).trans ?_)
    rcases ord with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [g.roof_eq,phase,zero_mul,zero_add]
      exact le_rfl
    · rw [max_comm,g.roof_eq,phase,zero_mul,zero_add]
      exact le_rfl
  have loc := H.upgrade_free hm (H.max y low)
  have rev := H.upgrade_free hn (H.max y' (H.add' z low))
  apply le_trans _ (g.payload_bill H ha.integral ..)
  apply le_trans _ ((plate.mul loc).mul rev).le
  rw [quotePad,frame,mul_assoc _ (g.plate _ _) _,mul_assoc]
  exact ((((g.pad_del H d last).del_mul (g.pad_del H e k)).del_right _).mul_right _).le

end Stencil.Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
