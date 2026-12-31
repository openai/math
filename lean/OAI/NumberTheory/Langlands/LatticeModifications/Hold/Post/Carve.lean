module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Drill
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Post.Pay
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Irrigate
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
Carve the tunnel with a drill.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
variable [Serre.Available.{0}]

variable {c : Rider x U m Y}

namespace Post
variable (P : Post c)

private abbrev hold (d : Drill c P.Z) (t : ℚ) := P.farm ⟨c.ice P.Z d.stamp, d.bank⟩ t

variable {P} {d : Drill c P.Z} (r : P.Runs d) {t : ℚ}
include r

private lemma pale : P.Z.White P.width := by
  obtain ⟨_, w⟩ := r.wave; exact w.white

private lemma notch (hp : 0 < t) (hq : t < 1) : Notch (hold P d t) := by
  have w := white (pale r) (sub_pos.mpr hq)
  have cold := r.cold
  have staff := cold.age
  obtain ⟨_, _, _, ag⟩ := cold.age
  refine {
    aboard := staff.aboard
    clear := fun i => by ext X; exact (ag.lamp i).dark X
    scale := ⟨1, zero_lt_one, tendsto_const_nhds.congr (fun i => (ag.lamp i).scale.symm)⟩
    active := ag.nonempty
    weather := ⟨w.supports, w.nonneg, ?_⟩
    delta := ?_
    finalMark := staff.finalMarker
    frozenNorm := cold.normed
    frozenWidth := cold.wide
    frozenAllowed := cold.allowed
    frozenMark := .of_forall fun _ => Finset.subset_union_left
    frozenSpare := cold.spare
    reserve_spare := Spare.empty
    reserve_valid := .of_forall fun _ => Finset.empty_subset _
    has_role := ag.scenery.rolesSeed.has
    bank := ag.scenery.regionSeed
    tends := r.purse
    regular := cold.regular
    gate := staff.canon.normal.mark.mono fun _ h => h.2
  }
  · intro i m
    obtain ⟨k, a⟩ := w.positive i m
    exact ⟨k, by_contra fun n => a.ne' (w.supports _ n), a⟩
  · have e : (hold P d t).x - (hold P d t).c = t•P.width := by
     change P.width - ((1 - t)•P.width) = _
     rw [sub_smul, one_smul, sub_sub_cancel]
    rw [e]
    have z := white (pale r) hp
    exact ⟨z.supports, z.nonneg⟩

private lemma casting (s : Notch (hold P d t)) {g w}
    (p : P.Z.White w) (a : (hold P d t).Seed g w) :
    d.Cast g w where
  grown := by
    have v := wide a.toFreshWord (p.supports.sub s.frozenWidth.supports)
    refine ⟨a.usage, v, ?_⟩
    rw [a.aux]
    exact bounded_above r.purse
  years := by rw [a.width]; exact a.year
  width := by rw [a.width]; exact sub_add_cancel _ _
  aux := a.aux
  fits := r.cold.age.fits (s.swell p a)

lemma Runs.tunnel : P.Tunnel where
  good := r.good
  swell := r.wave
  dig t hp hq := by
    let s := notch r hp hq
    refine ⟨_, s, ?_⟩
    intro w ww g a
    let p := casting r s (pale r) a
    have p' : d.Cast g ((1 : ℚ)•P.width) := by rw [one_smul]; exact p
    have l := r.lands zero_lt_one p'
    rw [one_smul] at l
    refine ⟨_, l.away, ?_, ?_⟩
    · obtain ⟨i, a', it⟩ := l.wave
      refine w.via a' (s.swell (pale r) a) ?_ _ l.iso (r.wins ww p)
      filter_upwards [it, r.cold.years] with j hj hy
      change _ ≤ g.year j + (c.ice P.Z d.stamp).year j
      rw [hy]
      exact hj.le
    · intro h b f
      have pos := sub_pos.mpr hq
      have bc := casting r s (white (pale r) pos) b
      exact ⟨_, (r.lands pos bc).away, r.moves pos zero_lt_one bc p' f⟩

lemma Runs.pays [FairFundAPI] : P.Pays := r.tunnel.pays

end Post
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
