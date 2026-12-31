module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Lathe
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen

/-! # Fees of equal width respect arbitrary tapes -/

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
  {p q : Sheet (x.machine m).N ℚ}
  (h : Val U F a m p) (k : Val U F a m q)

lemma fee_monic : (v.fee h).Monic :=
  (v.monic h).seq (IsoA.inv_monic _)

variable [OpenWater] {b s} (hb : t.Backed U F a m b s)
  (width : p.tag.width = q.tag.width)
  (yaw : p.tag.yaw = q.tag.yaw)
  (f : MX (x.machine m) p.box q.box)

include h k hb width yaw

omit [Serre.Available] in
lemma pass :
    ((t.office F a m).lease (m.station U F)).pass false p q f := by
  intro j
  have d := hb.choose_spec
  have r := d.lit.pledge.rates
  have z := r.zone h.live
  have stretch := (d.lit.stretch _ _ z _ (r.white z) le_rfl).2 j
  have tight := d.aboard.sail.tight stretch
  unfold Office.rate
  rw [Bool.or_false,← yaw]
  exact tight h.swarm (width.symm ▸ k.swarm) _

lemma natural_equal :
    v.see.map ((t.bill U F a m).reader.map p q f) ≫ₐ v.fee k =
    v.fee h ≫ₐ (step x U).totalMap _ _ ((x.viewer m).map f) := by
  apply (v.target k).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc,fee_target]
  have ht := (step x U).totalMap_hom _ _ (v.ok h) (v.ok k) ((x.viewer m).map f)

  erw [Mor.seq_assoc,ht,← Mor.seq_assoc,v.fee_target h]
  exact v.lease_natural h k f (pass h k hb width yaw f)

end Monocle
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
