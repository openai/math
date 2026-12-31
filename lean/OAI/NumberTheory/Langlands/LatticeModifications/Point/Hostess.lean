module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Ceremony
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleck.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Roast.Stew
public import OAI.NumberTheory.Langlands.LatticeModifications.Tide
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPaint

/-!
# Simultaneous native vouchers

* `serve`: large berth, no extra sensor mask. At each depth independently,
  paint the single mark tray with empty take slice. Pays the full lease.
* `award`: large berth, arbitrary sensor mask paying on simultaneous
  trays. Gives the refund: pays full projected rate through
  price K, up to flux loss indicated below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open _root_.Filter _root_.Topology Drift

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {o : Beacon B I} {l : S.Scope o.p}

namespace Study
variable {p : Nat.Primes} {a : S.Scope p} (s : Study a I)

omit [GenericKit] [VelocityKit] in
lemma quiet : Neutral a.perm (s.shape.profile false).word :=
  (s.climate.legal _ (by rw [s.slots]; exact Finset.mem_singleton_self _)).neutral false

abbrev shore := s.shape.one false s.quiet
abbrev cove : s.shore.Coast := fun _ => a.field.station s.root

omit [GenericKit] [VelocityKit] in
lemma cove_light : s.blotter.FirstLight s.U (radio s.cove) :=
  s.light.radio rfl

omit [GenericKit] [VelocityKit] in
lemma cove_reads : Reads s.cove (s.blot.foot a) := by
  have h := s.cove_light.reads
  unfold Blot.Reads at h
  rw [a.dayK_radio] at h
  exact h

omit [GenericKit] [VelocityKit] in
lemma cove_focus : ∃ d, s.blotter.Focus s.U (radio s.cove) d :=
  s.cove_light.focus s.climate.venue (by rw [s.slots]; exact Finset.mem_singleton_self _)

namespace Party
variable {s : Study l I} {D} (P : s.Party o D)

/-- Annual cold credit of the sensor mask. -/
def Credit (T : Tray l s.shore) (m : T.ι) (d' u c t : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∀ᶠ i in s.U.f,
    ∀ R, T.Placed (q := s.q i) (s := false) (h := s.quiet) R d' →
      (R m).root.center.string false ∈ s.blotter.center i →
      s.r.Paint P.w.slot R (s.m D i) (S.clock.spreadAxes s.blot.w) u c c δ
        (T.skip m t) (P.image i (u*c)) (s.stock D i).target

lemma Credit.widen {P : s.Party o D} {T : Tray l s.shore} {m d d' u c t}
    (h : P.Credit T m d u c t) (p : 0 < d) (le : d ≤ d') :
    P.Credit T m d' u c t := by
  obtain ⟨δ,b,h⟩ := h
  refine ⟨δ,b,h.mono fun _ hi R hR => hi R ⟨p,hR.foot,fun i => ?_⟩⟩
  exact Tags.String.LinkBox.mono (hR.synch i) (fun _ => le)

abbrev snow (T : Tray l s.shore) (d : ℝ) :=
  Tray.snow s.r P.w.slot (h := s.quiet) T s.blot.w d

end Party
end Study

variable (o l) [Serre.Available.{0}]

structure Beacon.Hostess : Prop where
  serve (s : Study l I) :
    ∃ W₀ : ℝ, ∀ {D}, s.Wears D → W₀ < D.W →
      ∀ {hc : (s.day o D).Valid s.U} {v : Viewport s.U}, v.Macro →
        ∀ {d}, 0 < d → ∀ x ∈ Set.Ioo 0 (s.u+1), (s.lease o D).Paid hc v d x
  award (s : Study l I) :
    ∀ {M : Finset s.shore.Coast}, (M : Set s.shore.Coast).Pairwise Wall.Shape.Coast.Apart →
    ∀ N : ℕ, ∃ j > (0 : ℝ),
    ∀ {D} (P : s.Party o D) {T : Tray l s.shore} {V}, T.Spaced M V →
    Fintype.card T.ι ≤ N →
    ∀ {m : T.ι}, T.root m = s.cove → T.foot m = s.blot.foot l →
    ∀ {d'}, s.blotter.Focus s.U (radio s.cove) d' →
    ∀ {d K b t loss}, 0 < d →
    (∀ i, d * (s.shape.arr false).boxSpeed o.p s.blot.w i ≤ d') →
    K < j * D.W → 0 ≤ b → 0 ≤ t → t < K-b/d →
    T.size * (s.blot.flux K-s.blot.flux (K-b/d)) + (s.lease o D).r t < loss →
    (∃ᶠ u in 𝓝[>] (0:ℝ), P.Credit T m d' u (K-b/d) t) →
    ∀ {x}, (∀ y, (s.day o D).Supplied P.hd P.v (P.snow T d) (K*d) y → x ≤ y) →
    Roast.Refund P.maskPic x b (T.size*s.blot.flux K) loss

end OAI.NumberTheory.Langlands.LatticeModifications.Point
