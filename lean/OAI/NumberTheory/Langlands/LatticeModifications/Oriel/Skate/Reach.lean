module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Skate.Alight
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High

/-! # Reach across a slide -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}
  {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {w : (x.scene U F m).seed.Obj}
  {b : x.Buttons} {s : ℕ → ℕ}
  {X : (x.venue U c F m).C.Obj} {f : X ⟶ ((x.scene U F m).gen c).obj w}
  {P Q R : Paint x m}

variable {n : T.Records} {G : Face}
    {e : (x.scene U F m).seed.Map (x.scene U G n).seed}
    {t : Narrow x} {a : ℚ}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}


namespace Skate

variable (k : Skate e t a d) {j : ℕ} (pr : (bare x U F m).Production F.cone j)


omit [Serre.Available] in
lemma cap_unfold (inc : F ⊆ G) {z : Qty} (s : F.supports z) :
    XP.cap G a z = XP.cap F a z :=
  congrArg (a * ·) (Finset.sum_subset inc (fun _ _ => s _)).symm

include k in
lemma wide_live (inc : F ⊆ G) (ne : F.Nonempty) (pos : 0 < a)
    {y : ℚ} (hy : 0 ≤ y) :
    ∀ᶠ z in upper F, XP.Live G a z y := by
  filter_upwards [upper_live ne pos hy] with z h
  exact ⟨k.persists _ h.white,hy,(cap_unfold inc h.white.supports).symm ▸ h.le⟩

variable [CastLaw] [CanvasLaw]
    (c w)
    (v : Monocle t U G a n)

section

variable (y : ℚ)

def Reissues (P : Paint x m) : Prop :=
  ∀ i, Monocle.Val U G a n (k.ep.seat (w,y) i) →
    Receipts.Valid U (Office.forms _ (k.prj w i).box) →
    ∃ r : Receipts (x.machine n) (k.ep.seat (w,y) i).box,
      Receipts.Valid U r ∧
        ∀ᶠ j in U.f, HEq
          (((t.duo G a n).hi y).claim r j)
          (P.claim (Office.forms _ (k.prj w i).box) j)

end

lemma reaches
    (slots : ∀ᶠ u in atTop, (k.exhibit c w pr).slot u)
    (inc : F ⊆ G) (ne : F.Nonempty) (pos : 0 < a)
    {j' : ℕ} (stock : (t.bill U G a n).Stocked j')
    {y : ℚ} (hy : 0 ≤ y)
    (jump : k.Reissues w y P) :
    (k.bridge c w pr).Reaches v y P := by
  have live := (k.exhibit c w pr).wide.eventually (k.wide_live inc ne pos hy)
  filter_upwards [slots,live] with u s l
  let i := bundle d u
  have val : Monocle.Val U G a n (k.ep.seat (w,y) i) :=
    k.ep.value (i := i) (p := (w,y)) stock
      (k.ep.paid_live w y i ((k.prj_width w i) ▸ (show XP.Live _ _ (k.prj w i).tag.width y from l)))
  obtain ⟨_,vr,h⟩ := jump _ val s.forms
  exact ⟨s,val,k.fee_lands pr v s val vr h⟩

lemma reaches_twin {y}
    (h : (k.bridge c w pr).Reaches v y P)
    (eq : Twin (m.station U F) P Q) :
    (k.bridge c w pr).Reaches v y Q := by
  have high := (k.exhibit c w pr).wide
  filter_upwards [h,high.eventually eq.1,high.eventually eq.2] with u l pq qp
  obtain ⟨z,val,land⟩ := l
  exact ⟨z,val,land.trans (le_antisymm (z.rates.le pq) (z.rates.le qp))⟩

end Skate
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
