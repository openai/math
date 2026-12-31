module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ViewFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Resolve

/-! # Hatch at the corner -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false


namespace Rig

variable (r : Rig t U F a m b s c z d)


variable {E : Ac.{0}} [Abel E] [Measured E]

namespace Ride
variable {r} (o : r.Ride E)


structure Hatch (p : knot t U F a m) : Prop where
  width : p.val.tag.width = r.label o.q
  yaw : p.val.tag.yaw = 0
  one : (t.bill U F a m).test.rank p = 1

lemma hatch : o.Hatch (r.k.point' (bundle d o.q)) where
  yaw := r.k.zero _
  one := r.k.cal'.pencil.rank _
  width := by
    refine Eq.trans (r.k.width _) ?_
    exact (r.k.point (bundle d o.q)).2.approaches.supports.extend_pack.symm.trans
      (congrArg F.extend (r.k.cal.pencil.label o.q))

variable {o} {p p' : knot t U F a m} (h : o.Hatch p)
include h

lemma Hatch.label (j : o.Hatch p') :
    (t.bill U F a m).test.label p = (t.bill U F a m).test.label p' := by
  change (XP.head F a).label p.val.tag.width p.val.tag.yaw =
    (XP.head F a).label p'.val.tag.width p'.val.tag.yaw
  rw [h.width,j.width,h.yaw,j.yaw]

lemma Hatch.total_width (w : (x.scene U F m).seed.Obj) :
    (purchase w p).tag.width = r.total w o.q := by
  erw [purchase,badge,Playbill.plate_width,h.width,r.total_eq]
  rfl


variable [CastLaw] [Service]
  {w : (x.scene U F m).seed.Obj} {y : ℚ}

lemma Hatch.sees (live : XP.Live F a (r.total w o.q) y) :
    Bino w y p :=
  bino r.backed.life.polished.toProduction.toStocked w p h.yaw
    ((h.total_width w).symm ▸ live)

omit [CastLaw] in
lemma Hatch.lens : Nonempty (r.Lens (0 + o.q) p) := by
  rw [zero_add]
  have pr := r.backed.life.polished.toProduction
  refine ⟨r.atPoint o.q ≪≫ Functor.isoWhiskerRight ?_ _⟩
  exact (seenIso pr.rich.toRanked (o.hatch.label h) (o.hatch.one.trans h.one.symm)).some

end Ride
end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
