module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle

/-! # Turning a fee at a valuable sheet -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


namespace Monocle

variable (v : Monocle t U F a m)

abbrev Val (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)
    (q : Sheet (x.machine m).N ℚ) :=
  Valuable (m.station U F) (XP.head F a) q

variable {p q : Sheet (x.machine m).N ℚ}

abbrev target (h : Val U F a m p) :=
  (step x U).totalIso ((x.viewer m).obj p.box) (v.ok h)

/-- Paid viewer value into the total bare wire. -/
abbrev fee (h : Val U F a m p) :=
  v.ι h ≫ₐ (v.target h).inv

lemma fee_target (h : Val U F a m p) :
    v.fee h ≫ₐ (v.target h).hom = v.ι h := by
  rw [fee, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

lemma fee_isIso (h : Val U F a m p) (zero : p.tag.yaw = 0) :
    (v.fee h).IsIso :=
  (v.whole h zero).seq (IsoA.inv_isIso _)


lemma natural_fee (h : Val U F a m p) (k : Val U F a m q)
    (whole : (v.ι k).IsIso) (f : MX (x.machine m) p.box q.box) :
    v.see.map ((t.bill U F a m).reader.map p q f) ≫ₐ v.fee k =
    v.fee h ≫ₐ (step x U).totalMap _ _ ((x.viewer m).map f) := by
  apply (v.target k).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc,fee_target]
  have ht := (step x U).totalMap_hom _ _ (v.ok h) (v.ok k) ((x.viewer m).map f)
  erw [Mor.seq_assoc,ht,← Mor.seq_assoc,v.fee_target h]
  exact v.toMonoView.natural_full h k f whole


end Monocle

abbrev faceIso {A : Ac} {X Y : A} (e : IsoA X Y) : X ≅ Y :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

abbrev Monocle.feeIso (v : Monocle t U F a m)
    {p : Sheet (x.machine m).N ℚ} (h : Monocle.Val U F a m p)
    (zero : p.tag.yaw = 0) :=
  faceIso (v.fee_isIso h zero).iso

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
