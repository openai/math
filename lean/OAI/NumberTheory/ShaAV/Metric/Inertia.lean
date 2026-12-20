module

public import OAI.NumberTheory.ShaAV.AV.Basic
public import OAI.NumberTheory.ShaAV.Metric.Aff
public import OAI.NumberTheory.ShaFiniteness.Pad.API

/-! ## Inertia preserves residue disks -/

public section
noncomputable section

namespace SAV.PV

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

lemma Rat.chord_inertia [Pads] {X : PV} {p : Nat.Primes} {e : Pad p} {x : X} {g : AutC}
    (hx : X.Rat (padAlg e) x) (hg : X.Stable g) (hi : g ∈ inertia e) :
    X.chord (.fin e) (X.act g x) x < 1 := by
  obtain ⟨i,hp⟩ := X.exists_peak (.fin e) x
  have hn : X.coord (X.act g x) i ≠ 0 := by simpa [hg.coord_act] using hp.ne
  apply (X.chord_le_aff _ hn x).trans_lt
  rw [World.loss_ultra, one_mul]
  apply World.sup_lt _ one_pos
  intro j
  rw [Pi.sub_apply, show X.aff (X.act g x) i j = g (X.aff x i j) by
    simp [aff, hg.coord_act]]
  exact Pads.residue hi (div_mem (hx j) (hx i)) (hp.aff_le j)

end SAV.PV
