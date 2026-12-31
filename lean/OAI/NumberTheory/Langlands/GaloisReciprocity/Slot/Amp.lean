module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIThin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree

/-!
# Amplified ultralimit representatives

We will pass finite wiring to the limit. In the finite wiring,
most objects are still of infinitesimal width. `Rep` combines amplification
with the passage; it carries arrows and cuts across to the macroscopic world.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

variable {I : Type} {U : UFrame I} {R : Arith} {p : Passage U (fun _ => R) R}
  {H A B C : I → R.Bundle} {X Y Z : R.Bundle}

/-- Witness representing a sequence of bundles, after amplifying by `H`. -/
structure Rep (p : Passage U (fun _ => R) R) (H A : I → R.Bundle) (X : R.Bundle) where
  bridge : Bridge p (fun i => (H i).tensor (A i)) X

namespace Rep

variable (a : Rep p H A X) (b : Rep p H B Y) (c : Rep p H C Z)

def mor (f : ∀ i, Mor (A i).obj (B i).obj) : Mor X.obj Y.obj :=
  a.bridge.mor b.bridge (fun i => (H i).obj ◁ₐ f i)

def Cut (D : ∀ i, (A i).Cut) (x : X.Cut) : Prop :=
  a.bridge.Cut (fun i => (tLeft (H i).gen).sub (D i)) x

lemma mor_seq (f : ∀ i, Mor (A i).obj (B i).obj) (g : ∀ i, Mor (B i).obj (C i).obj) :
    a.mor c (fun i => f i ≫ₐ g i) = a.mor b f ≫ₐ b.mor c g := by
  unfold mor
  simp only [wl_seq]
  rw [← Bridge.mor_seq]

lemma mor_congr {f g : ∀ i, Mor (A i).obj (B i).obj} (h : ∀ᶠ i in U.f, f i = g i) :
    a.mor b f = a.mor b g :=
  Bridge.mor_congr _ _ (h.mono fun _ hi => by rw [hi])

include a in
lemma tendsto_rank : Tendsto (fun i => (H i).rank * (A i).rank) U.f (𝓝 X.rank) :=
  a.bridge.tendsto_rank.congr (fun _ => R.rank_tensor _ _)

lemma genMor (f : ∀ i, Mor (A i).obj (B i).obj) :
    a.bridge.GenMor b.bridge (fun i => (H i).gen ◁ₐ (A i).map (B i) (f i))
      (X.map Y (a.mor b f)) := by
  unfold mor
  apply (a.bridge.GenMor_mor ..).congr (Eventually.of_forall ?_)
  intro i
  rw [Bundle.map_tensor, Bundle.map_aid]

variable {a b}

namespace Cut

variable {D D' : ∀ i, (A i).Cut} {x x' : X.Cut}

lemma tendsto_rk (hx : a.Cut D x) :
    Tendsto (fun i => (H i).rank * rk (D i)) U.f (𝓝 (rk x)) := by
  refine (Bridge.Cut.tendsto_rk hx).congr (fun i => ?_)
  exact (R.rank_iso ((R.exact_leftG (H i).gen).leftExact.objComp_isIso (D i)).iso).symm.trans
    (R.rank_tensor _ _)

lemma mono (hx : a.Cut D x) (hy : a.Cut D' x') (h : ∀ᶠ i in U.f, D i ≤ D' i) :
    x ≤ x' :=
  Bridge.Cut.mono hx hy (h.mono fun _ hi => (tLeft _).sub_mono hi)

lemma eq (hx : a.Cut D x) (hy : a.Cut D' x') (h : ∀ᶠ i in U.f, D i = D' i) :
    x = x' :=
  le_antisymm (hx.mono hy (h.mono fun _ hi => hi.le)) (hy.mono hx (h.mono fun _ hi => hi.ge))

lemma sup (hx : a.Cut D x) (hy : a.Cut D' x') : a.Cut (fun i => D i ⊔ D' i) (x ⊔ x') :=
  (Bridge.Cut.sup hx hy).congr
    (Eventually.of_forall fun i => ((R.exact_leftG (H i).gen).sub_sup ..).symm)

lemma pull (hx : a.Cut D x) (b : Rep p H B Y) (f : ∀ i, Mor (B i).obj (A i).obj) :
    b.Cut (fun i => ((B i).map (A i) (f i)).pull (D i)) ((Y.map X (b.mor a f)).pull x) :=
  ((b.genMor a f).pull hx).congr
    (Eventually.of_forall fun i => ((R.exact_leftG (H i).gen).sub_pull ..).symm)

lemma push (hx : a.Cut D x) (b : Rep p H B Y) (f : ∀ i, Mor (A i).obj (B i).obj) :
    b.Cut (fun i => ((A i).map (B i) (f i)).push (D i)) ((X.map Y (a.mor b f)).push x) :=
  ((a.genMor b f).push hx).congr
    (Eventually.of_forall fun i => ((R.exact_leftG (H i).gen).sub_push ..).symm)

end Cut
end Rep

private lemma align (b : Bridge p B Y) (f : ∀ i, Mor (A i).obj (B i).obj)
    (hf : ∀ᶠ i in U.f, (f i).Monic)
    (hr : Tendsto (fun i => (B i).rank - (A i).rank) U.f (𝓝 0))
    (hd : Tendsto (fun i => (B i).deg - (A i).deg) U.f (𝓝 0)) :
    ∃ a : Bridge p A Y, a.mor b f = aid _ := by
  have := p.coherent
  have ui : UI U A := b.ui.of_mono (hf.mono fun _ h => ⟨_,h⟩) hr hd
  let a := p.bridge ui
  have e : (a.mor b f).IsIso := by
    apply R.isIso_of_deg
    · exact Bridge.mor_monic _ _ hf
    · rw [← Bundle.rank_eq_rk, ← Bundle.rank_eq_rk]
      exact (sub_eq_zero.mp (tendsto_nhds_unique (b.tendsto_rank.sub a.tendsto_rank) hr)).symm
    · exact (sub_eq_zero.mp (tendsto_nhds_unique (b.tendsto_deg.sub a.tendsto_deg) hd)).le
  refine ⟨a.via e.iso, ?_⟩
  refine Eq.trans ?_ e.iso.inv_hom
  change _ = _ ≫ₐ a.mor b f
  simpa using a.via_mor b e.iso (.refl _) f

lemma align_iso (b : Bridge p B Y) (e : ∀ i, IsoA (A i).obj (B i).obj) :
    ∃ a : Bridge p A Y, a.mor b (fun i => (e i).hom) = aid _ := by
  apply align
  · exact Eventually.of_forall fun i => (e i).hom_monic
  · refine tendsto_const_nhds.congr (fun i => ?_)
    rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk, R.rk_iso (e i), sub_self]
  · exact tendsto_const_nhds.congr fun i => (sub_eq_zero.mpr (R.deg_iso (e i)).symm).symm

lemma deg_tensor (X Y : R.Bundle) :
    (X.tensor Y).deg = X.rank * Y.deg + X.deg * Y.rank := by
  rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk]
  exact R.deg_tensor X.obj Y.obj

/-- A nearly-full mono into the source bundle can be arranged to go to identity. -/
lemma Rep.align (b : Rep p H B Y) (hH : ∀ i, (H i).deg = 0)
    (f : ∀ i, Mor (A i).obj (B i).obj) (hf : ∀ᶠ i in U.f, ((A i).map (B i) (f i)).Monic)
    (hr : Tendsto (fun i => (H i).rank * ((B i).rank - (A i).rank)) U.f (𝓝 0))
    (hd : Tendsto (fun i => (H i).rank * ((B i).deg - (A i).deg)) U.f (𝓝 0)) :
    ∃ a : Rep p H A Y, a.mor b f = aid _ := by
  refine Exists.elim (Slot.align b.bridge (A := fun i => (H i).tensor (A i))
      (fun i => (H i).obj ◁ₐ f i) ?_ ?_ ?_) (fun a h => ⟨⟨a⟩, h⟩)
  · exact hf.mono fun i hi => (R.exact_left _).map_monic ((Bundle.monic_map_iff ..).mp hi)
  · refine hr.congr fun i => ?_
    rw [mul_sub]
    exact congrArg₂ _ (R.rank_tensor ..).symm (R.rank_tensor ..).symm
  · exact hd.congr fun i => by simp [deg_tensor, hH, mul_sub]

namespace Rep

lemma mor_aid (a : Rep p H A X) : a.mor a (fun _ => aid _) = aid _ := by
  simp [mor]
  exact a.bridge.mor_aid

lemma Cut_top (a : Rep p H A X) : a.Cut (fun _ => ⊤) ⊤ := by
  simp only [Cut, AF.sub_top]
  exact a.bridge.Cut_top

variable (a : Rep p H A X) (b : Bridge p B Y)

/-- Tensor extension of a representative. -/
def tensor : Rep p H (fun i => (A i).tensor (B i)) (X.tensor Y) :=
  ⟨(align_iso (a.bridge.tensor b)
    (A := fun i => (H i).tensor ((A i).tensor (B i)))
    (fun i => (tAssoc (H i).obj (A i).obj (B i).obj).symm)).choose⟩

lemma mor_tensor_assoc :
    (a.tensor b).bridge.mor (a.bridge.tensor b)
      (fun i => (tAssoc (H i).obj (A i).obj (B i).obj).inv) = aid _ :=
  (align_iso (a.bridge.tensor b)
    (A := fun i => (H i).tensor ((A i).tensor (B i)))
    (fun i => (tAssoc (H i).obj (A i).obj (B i).obj).symm)).choose_spec

lemma mor_tensor {D : I → R.Bundle} {W : R.Bundle} (c : Rep p H C Z) (d : Bridge p D W)
    (f : ∀ i, Mor (A i).obj (C i).obj) (g : ∀ i, Mor (B i).obj (D i).obj) :
    (a.tensor b).mor (c.tensor d) (fun i => f i ⊗ₐ g i) =
      a.mor c f ⊗ₐ b.mor d g := by
  unfold mor
  apply Eq.trans (Mor.seq_aid _).symm
  refine Eq.trans ?_ (Mor.aid_seq _)
  rw [← c.mor_tensor_assoc d, ← a.mor_tensor_assoc b, ← Bridge.mor_tMap,
    ← Bridge.mor_seq, ← Bridge.mor_seq]
  exact Bridge.mor_congr _ _ (Eventually.of_forall fun i => tAssoc_inv_nat _ (f i) (g i))

lemma Cut_tensor {D : ∀ i, (A i).Cut} {E : ∀ i, (B i).Cut} {x : X.Cut} {y : Y.Cut}
    (hx : a.Cut D x) (hy : b.Cut E y) :
    (a.tensor b).Cut (fun i => (D i).tensor (E i)) (x.tensor y) := by
  have h := ((a.tensor b).bridge.GenMor_mor (a.bridge.tensor b)
    (fun i => (tAssoc (H i).obj (A i).obj (B i).obj).inv)).pull
    (Bridge.Cut.tensor hx hy)
  rw [mor_tensor_assoc, Bundle.map_aid, Mor.aid_pull] at h
  refine h.congr (Eventually.of_forall fun i => ?_)
  rw [Bundle.map_tAssoc_inv, ← IsoA.push_eq_pull, ← Sb.top_tensor, Sb.assoc_push_tensor,
    Sb.top_tensor]

lemma Cut_tensor_left {D : ∀ i, (A i).Cut} {x : X.Cut} (hx : a.Cut D x) :
    (a.tensor b).Cut (fun i => (tRight (B i).gen).sub (D i)) ((tRight Y.gen).sub x) := by
  simpa only [Sb.tensor_top] using a.Cut_tensor b hx b.Cut_top

lemma Cut_tensor_right {D : ∀ i, (B i).Cut} {y : Y.Cut} (hy : b.Cut D y) :
    (a.tensor b).Cut (fun i => (tLeft (A i).gen).sub (D i)) ((tLeft X.gen).sub y) := by
  simpa only [Sb.top_tensor] using a.Cut_tensor b a.Cut_top hy

end Rep

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
