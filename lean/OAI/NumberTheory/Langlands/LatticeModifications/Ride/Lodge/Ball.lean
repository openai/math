module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlist
public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.RideShelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Recital

/-!
# Gala performance for enlisted models
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Wall AG Campaign

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} [Serre.Available.{0}]

namespace Ride

variable {H : Fleet R p} {fit : l.Quake → Prop}
  {d : Ride H fit} {Z : Finset ℕ} {σ : Type}
  {J : Type} [Fintype J] [DecidableEq J] {Q : Wall.Shape (l.roster J)}
  {B : Bunker Q}


namespace Lodge
variable {r : d.Lodge Z σ B}
  {i : B.I} (u : r.Stage i)

namespace Stage
variable {A : Badges} (ok : d.ok Z A)

abbrev atWord : Ward (B.M i) (d.U.Sky (d.r.poses A)) :=
  u.law.ward d.r d.U A u.w (ok.slots.symm ▸ u.views) (r.estate.L i (r.L.width d.t A))

lemma fee_eq (a) :
    d.fee r.L A (B.fee i a) = (u.atWord ok).fee a := by
  obtain rfl := ok.slots
  funext x
  apply congrArg lim
  apply Filter.map_congr
  exact (x.tendsto.eventually (u.fees a)).mono fun _ h => h _

lemma still_eq (hv : d.box.valid A) (a) :
    d.still r.L A (B.fee i a) =
      (u.atWord ok).tab (d.box.surface A hv) (d.r.Home d.U A) a := by
  rw [d.still_eq r.L hv, u.fee_eq ok]
  rfl

end Stage

namespace Ready
variable (s : r.Ready)
include s

private lemma pack {x y : σ → ℝ} {f b : B.Site → ℝ} {a : ℝ}
    (hb : b ∈ B.costs)
    (hw : r.estate.weak (a • y - x) (a • f - b)) (h : ℝ) :
    ∀ᶠ i in B.skyfilter, B.Has i f → ∃ D E : B.Fee i,
      B.fee i D = b + h • 1 ∧ B.fee i E = b ∧
      a • r.estate.H i y (B.rep i f) - r.estate.H i x D ∈ (B.M i).special.gd.weak := by
  filter_upwards [s.sound.eventually_weak hw, s.sound.eventually_has hb] with i hi hb hf
  refine ⟨B.rep i b + (h / B.depth i) • VDivR.scalar _, B.rep i b, ?_, hb, ?_⟩
  · rw [map_add, show B.fee i (B.rep i b) = b from hb, s.sound.fee_const]
    ext
    simp
  · rw [r.estate.H_shift, ← r.estate.H_smul, ← r.estate.H_sub, ← s.sound.rep_smul hf,
      ← s.sound.rep_sub (hf.smul _) hb]
    exact hi.2

lemma program [HaveLayout] [RecitalLaw.{0,1,0}]
    (base : d.Base) : d.Program r.L := by
  rintro ⟨A0,h0⟩ tent cap -
  have v0 := d.station.mono h0.sub
  have leg := v0.legal
  have lim := v0.v
  rw [h0.slots] at leg lim
  obtain ⟨M,m⟩ := HaveLayout.arrange d.r d.U Z leg lim
  refine ⟨M.cone, M.goodCone, ⟨m.one,fun _ => zero_lt_one⟩, ?_⟩
  intro y f hf h _ _ ι _ A b a hv plays
  have := s.sound.neBot
  obtain ⟨i,⟨u⟩,⟨hi,weak⟩,pack⟩ := (s.high.and ((s.sound.eventually_weak hf.weak).and
    (eventually_all.mpr fun k =>
      s.pack (plays k).2.1.mem (plays k).2.2.2.2 h))).exists
  choose D E hD hE cover using fun k => pack k hi
  have proper := (u.warrant h0 (base.valid _ h0.sub)).proper
  apply Gala.served (w := u.w) (hv := u.views) (M := M) (a := A)
    (ha := fun k => (plays k).1.slots)
    (P := fun k => d.box.surface _ (hv k)) (s := u.law)
    (J := r.estate.H i y (B.rep i f)) (L := fun k => r.estate.L i (r.L.width d.t (A k)))
    (d := D) (e := E)
  refine
    { stage := ⟨lim,leg,u.sees,m,fun _ _ _ _ => rfl⟩
      unit := tendsto_const_nhds.congr (fun i => (d.width i).symm)
      proper := proper
      warrant := fun k => u.warrant (plays k).1 (hv k)
      budget := ?_
      weak := weak
      ap := fun k => (plays k).2.2.2.1
      covers := cover
      pair := fun k => ?_
      invoice := ⟨tent, cap, ?_⟩ }
  · change _ ≤ (r.estate.orchard r.ledger).gross y * (B.dim.factorial : ℝ)
    rw [s.sound.gross_H s.paid i _ (B.rep i f), Statute.gross, ← proper.dim, u.crop,
      s.paid.dim, mul_comm]
  · constructor
    · have e := u.still_eq (plays k).1 (hv k) (D k)
      rw [hD] at e
      exact e
    · have e := u.still_eq (plays k).1 (hv k) (E k)
      rw [hE] at e
      exact e
  · filter_upwards [eventually_all.mpr fun k => u.fees (D k)] with j hj x
    refine ⟨r.loc x, fun _ _ p c w => ⟨⟨p,c,w⟩,rfl⟩, fun k => ?_⟩
    rw [← hj k x, hD]
    change h + b k _ = b k _ + h * 1
    rw [mul_one, add_comm]

end Ready
end Lodge
end Ride
end OAI.NumberTheory.Langlands.LatticeModifications
