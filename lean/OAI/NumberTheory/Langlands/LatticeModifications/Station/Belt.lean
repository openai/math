module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck

/-!
# Station locality on a set of badges

Changing the unused chips and colors doesn't affect a station lease.
Here even use the same scores and reference, the same venue and lens.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open Lab
variable {K : LabelKit}

private lemma packed {ι : Type} [Fintype ι] {D : Lab K → Type*}
    (w : Weaver D) {f g : ι → Lab K} (h : f = g)
    {x : ∀ i, D (f i)} {y : ∀ i, D (g i)} (hxy : ∀ i, x i ≍ y i) :
    w.weave (Parts.pack f) x ≍ w.weave (Parts.pack g) y := by
  subst g
  obtain rfl : x = y := funext fun i => eq_of_heq (hxy i)
  rfl

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

/-- Same on A; to compare capsules we also preserve venue and lens by construction. -/
structure Belt (r r' : Station I l y) (A : Badges) : Prop where
  chip : ∀ b ∈ A, r.x b = r'.x b
  side : ∀ i b, b ∈ A → (r.s i).side b.col = (r'.s i).side b.col
  color : ∀ i b, b ∈ A → (r.s i).color b.col = (r'.s i).color b.col
  score : ∀ i, (r.s i).score = (r'.s i).score

  score0 : r.s0.score = r'.s0.score
  reference : ∀ i, (r.s i).reference = (r'.s i).reference
  reference0 : r.s0.reference = r'.s0.reference

abbrev update (r r' : Station I l y) : Station I l y :=
  { r' with v := r.v, lens := r.lens }

variable {r r' : Station I l y} {A : Badges} (h : r.Belt r' A)
include h

private lemma branch_eq (R : RateAtlas K) (P : Reserve) (i : I) :
    branch (S.chassis.brocade R r.x (r.lens i).layer P) (r.word A i) =
    branch (S.chassis.brocade R r'.x (r.lens i).layer P) (r.word A i) := by
  funext ⟨j,hj⟩
  rcases Finset.mem_image.mp hj with ⟨b,hb,rfl⟩
  dsimp only [branch, Chassis.brocade]
  rw [h.chip b hb]

section
variable [GenericKit.{0}] {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  (D : Vox R p C) (P : Reserve) (i : I)

lemma Belt.bundle :
    r.bundle D P A i = (r.update r').bundle D P A i :=
  congrArg (fun x => D.wire (pack x)) (branch_eq h R P i)

lemma Belt.cut (X : r.poses A i) :
    r.cut D P A i X ≍ (r.update r').cut D P A i X := by
  dsimp only [Station.cut, update, Vox.panelCut, Weaver.tuck]
  apply packed D.weave (branch_eq h R P i)
  rintro ⟨j,hj⟩
  have hb : j.1 ∈ A := by
    rcases Finset.mem_image.mp hj with ⟨b,hb,rfl⟩
    exact hb
  have hs : j.1.slot ∈ A.slots := Finset.mem_image.mpr ⟨_,hb,rfl⟩
  rw [Vox.signalCut_eq _ _ _ _ _ _ j hs, Vox.signalCut_eq _ _ _ _ _ _ j hs]
  unfold Venue.Pose.songs Venue.Pose.site
  dsimp only [branch, Chassis.brocade]
  rw [h.color _ _ hb, h.side _ _ hb, h.score, h.chip _ hb]
end

lemma Belt.unit (q : Gears) (i : I) :
    r.unit q A i = (r.update r').unit q A i := by
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [Gears.unit, update, Station.micro]
  split
  · congr 1
    · apply congrArg Prod.snd
      apply congrArg
      refine Finset.sup'_congr _ rfl ?_
      intro b hb
      have := (Badges.mem_atSlot.mp hb).1
      dsimp only [Schedule.ratio]
      rw [h.color _ _ this, h.reference, h.chip _ this]
    · refine Finset.prod_congr rfl (fun b hb => ?_)
      rw [h.chip _ (Badges.mem_atSlot.mp hb).1]
  · rfl

variable [GenericKit.{0}] {R : RateAtlas K} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  (D : ∀ i, Vox R p (C i)) (q : Gears) (P : Reserve)

omit h in
private lemma cap_ext {T : I → Type*} {c d : Capsule C T}
    (hb : ∀ i, c.bundle i = d.bundle i) (hc : ∀ i t, c.cut i t ≍ d.cut i t)
    (hm : ∀ i, c.mass i = d.mass i) (hu : ∀ i, c.unit i = d.unit i) :
    c = d := by
  cases c
  cases d
  dsimp at *
  cases funext hb
  cases funext hm
  cases funext hu
  cases funext (fun i => funext (fun t => eq_of_heq (hc i t)))
  rfl

lemma Belt.capsule :
    r.capsule D q P A = (r.update r').capsule D q P A := by
  refine cap_ext (fun i => h.bundle (D i) P i) (fun i t => h.cut (D i) P i t) ?_ ?_
  · intro i
    dsimp only [Station.capsule, Schedule.weight, update, micro]
    rw [h.score]
  · intro i
    change (r.unit q A i / _ * _) = _
    rw [h.unit q i]
    rfl

variable {j : ℕ} (f : Fleck r.v j)

lemma Belt.lease (c : Capsule C (r.poses A)) :
    r.lease A f c = (r.update r').lease A f c := by
  apply Lease.ext
  · funext i t
    apply Set.ext
    intro X
    apply and_congr_right
    intro _
    dsimp only [Venue.Pose.Inside, micro, update]
    exact forall_congr' fun b => forall_congr' fun hb => by rw [h.chip b hb]
  · funext a
    dsimp only [Station.lease, Schedule.sigma, Schedule.weight, Schedule.vol, update]
    rw [h.score0, h.reference0]

lemma Belt.settled [Serre.Available.{0}] (U : UFrame I) (a : ℝ) :
    (∃ hv, (r.lease A f (r.capsule D q P A)).Settled (U := U) hv a) ↔
    ∃ hv, ((r.update r').lease A f ((r.update r').capsule D q P A)).Settled (U := U) hv a := by
  rw [h.lease f, h.capsule]

end OAI.NumberTheory.Langlands.LatticeModifications.Station
