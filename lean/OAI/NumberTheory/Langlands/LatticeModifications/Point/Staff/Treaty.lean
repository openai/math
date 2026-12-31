module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Ice
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Larder

/-! Static contract with kitchen. Includes palette, race, and calibration between high echoes and rooms. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} {s : Study l I}
    {t : Deck s} {R : Record t}

structure Treaty (R : Record t) where
  race : roots s
  A : ℝ
  P : ℝ
  tap : ℝ
  γ : ℝ

lemma shore_dim (s : Study l I) : (shore s).dim = S.clock.totalDim := by
  simpa using (g s).dim (g s).base

namespace Treaty
variable (r : Treaty R)

set_option backward.isDefEq.respectTransparency.types false in
abbrev pantry : Pantry t.D.A where
  I := R.J
  V := B s
  X := R.X
  H := targetH s R.X
  album := t.album
  w := R.w
  L := R.stripes
  r := R.r
  P := r.P
  σ := 1


abbrev labels (T : Patch s) := R.users r.race T

structure Good : Prop where
  ready : R.Ready
  pantry : r.pantry.Good
  tax : R.Tax r.A r.P
  called : R.Called r.race
  tap : 0 < r.tap
  γ : 0 < r.γ
  hears : R.r.boost * (R.r.slope * (R.r.length * r.tap)) < 1
  speed (j) : r.γ * (s.shape.arr false).boxSpeed p s.blot.w j ≤ r.tap

private lemma small {a b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), x*a < b :=
  (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.mul_const a)).eventually (gt_mem_nhds (by simpa))

lemma issue (hr : R.Ready) (d : 0 < S.clock.totalDim) (y : (shore s).Coast) :
    ∃ r : Treaty R, r.Good ∧ y ∈ r.race ∧
      (r.race : Set (shore s).Coast).Pairwise Shape.Coast.Apart := by
  obtain ⟨race,mem,apart,called⟩ := R.called y
  obtain ⟨A,h⟩ := hr.tax
  obtain ⟨P,tax,large⟩ := (h.and (eventually_gt_atTop (R.w.K^2))).exists
  have ev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,pos,hx⟩ := (ev.and
    (small (a := R.r.boost * R.r.slope * R.r.length) zero_lt_one)).exists
  obtain ⟨γ,g,k⟩ := (ev.and (eventually_all.mpr fun i =>
    small (a := (s.shape.arr false).boxSpeed p s.blot.w i) pos)).exists
  let r : Treaty R := ⟨race,A,P,x,γ⟩
  refine ⟨r,⟨hr,?_,tax,called,pos,g,?_,fun i => (k i).le⟩,mem,apart⟩
  · obtain ⟨_,pn⟩ := hr.music
    exact ⟨pn.toKlavier,hr.works,zero_le_one,hr.law,hr.law.big,hr.dim,
      d.trans_le (shore_dim s).symm.le,large⟩
  · simpa [r, mul_comm x, mul_assoc] using hx

lemma close {c ε} (h : R.Fit c ε) : r.pantry.Close c.m ε :=
  ⟨⟨fun _ i => (h.1.mix.cash i).imp fun _ => Eq.symm,
    fun _ i => (h.1.mix.pos i).le,fun _ => h.1.mix.total⟩,
    (tilt_room s R.X t.k h.1).1,(tilt_room s R.X t.k h.1).2⟩

lemma Good.pools [HaveLocale] {r : Treaty R} (h : r.Good) {T : Patch s} {x d}
    (loss : ∀ y ∈ r.race, T.loss y ≤ cuspy x ^ (-d)) :
    r.pantry.Pools (r.labels T) x d :=
  ⟨R.well_read _ _,fun i =>
    (T.users_loss ..).le.trans (loss _ (h.called i).call_mem)⟩

end Treaty
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
