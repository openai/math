module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Verdict

/-!
# Verdict after lag

A cut before lag has a rank too. In this situation we get the
same RR test, **also** for the pre-lag rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply
open Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

variable {X : I → WireSys B.N}

/-- Loupe after choosing measurement spots on a mission. -/
abbrev Loupe.during (L : Loupe I) (r : Mission.Run X o l y) : Loupe r.Log :=
  L.reindex (r.down L.frame)

/-- Validity test for the pre-lag cuts.

Each cut here pertains to a speed index i. A representative family
for all these cuts gives their actual realizations through lag. We
ask for the verdict on *every* such family, not on merely a canonical
one. -/
structure LagVerdict (L : Loupe I) (f : Face) (r : Mission.Run X o l y) (t : Terrain l y)
    (A : Badges) (pre : ∀ i, B.Cuts S (X i) (L.letters A i)) : Prop where
  works : r.Works L.frame
  verdict {cut} : r.Takes L.frame pre cut →
    Verdict (o := o) (L.during r) f r.site t A cut

namespace LagVerdict

variable {L : Loupe I} {f : Face} {r : Mission.Run X o l y} {t : Terrain l y} {A : Badges}
    {pre : ∀ i, B.Cuts S (X i) (L.letters A i)}
variable (h : LagVerdict L f r t A pre)
include h

lemma representative :
    ∃ cut, r.Takes L.frame pre cut :=
  ⟨r.lifted pre, h.works.takes pre⟩


lemma rank_change {cut} (takes : r.Takes L.frame pre cut) :
    Tendsto (fun j =>
      (rk (cut j) - rk (pre j.1)) / (r.site j).unit B.gears (L.letters A j.1))
      (L.during r).f (𝓝 0) := by
  let z := (L.during r).zoom
  have v : (Terrain.land r.site t z).Valid (r.during L.frame) A := (h.verdict takes).valid
  obtain ⟨c,hc,hm⟩ := Terrain.cap_mass_le o v
  have cp : 0 < c := zero_lt_one.trans_le hc
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have pos (i) := mul_pos (div_pos e cp) (L.letters A i).mass_pos
  filter_upwards [hm, h.works.rank takes pos] with j hmj hr
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Terrain.unit_pos ..),
    div_lt_iff₀ (Terrain.unit_pos ..)]
  apply hr.trans_le
  rw [Terrain.prize_unit] at hmj
  apply (mul_le_mul_of_nonneg_left hmj (div_pos e cp).le).trans
  rw [← mul_assoc, div_mul_cancel₀ _ cp.ne']
  exact le_rfl

/-- RR with the pre-lag rank. -/
lemma rr :
    Tendsto (fun j =>
      rk (pre j.1) / (r.site j).unit B.gears (L.letters A j.1) - (r.site j).sched.harvest A)
      (L.during r).f (𝓝 0) := by
  obtain ⟨cut,k⟩ := h.representative
  have h' := (h.verdict k).rr.sub (h.rank_change k)
  rw [sub_zero] at h'
  refine h'.congr (fun j => ?_)
  rw [sub_div]
  have aux (x y z : ℝ) : x - z - (x - y) = y - z := by abel
  exact aux (rk (cut j) / (r.site j).unit B.gears (L.letters A j.1)) _ _

end LagVerdict

variable {L : Loupe I} {f : Face} {r : Mission.Run X o l y} {t : Terrain l y} {A : Badges}

lemma ofWins (w : o.Income l) (cal : L.Calibrated f)
    (works : r.Works L.frame)
    (climate : Terrain.Climate (r.during L.frame) f r.site t) (fits : Terrain.Fits f t)
    (sub : A ⊆ L.pool) (single : A.slots.card = 1)
    {pre : ∀ i, B.Cuts S (X i) (L.letters A i)}
    (win : r.Wins L.frame t L.zoom A pre) :
    LagVerdict L f r t A pre := by
  refine ⟨works, fun takes => ?_⟩
  have live := works.live climate (cal.on sub)
  apply ofPrize w (cal.reindex _) climate fits sub single
  exact (live.wins takes).mp win

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
