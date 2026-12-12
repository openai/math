module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.BandSplitting
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.JointLayout
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShortRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IdealAlignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.FiniteMonodromy

/-!
# Retuning one slot in a joint instrument

Energy-preserving embedding when only one block varies.
And the application of `ShortRecovery` to a whole short chain of excursions:
`Solvent.endorses`. *Arithmetic estimates* endgame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open SurfaceMetric Arena Filter Equiv ArithmeticLayout OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open scoped UpperHalfPlane

namespace ShearCalibration

/-- A punctured-line consequence of hyperbolic geometry. -/
class CoverDepthLaw : Prop where
  has {U : TopologicalSpace.Opens ℂ} {p : ℍ → U} (hp : Fleet .hyp p) :
    ∃ g, Coast g p ∧
      ∀ {X : Type 1} [MetricSpace X] {f : ℍ → X} {L}, LipschitzWith L f →
      ∃ d : Depth U, d.Span g p f

variable [Digit] {A : Arena}
  {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
  {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
  {t : Therm} {k D ε : ℝ}

variable [Expo.FinitePricing] [ArenaPricing] [CoverDepthLaw] [A.Spry]

lemma Oval.map
    {ρ : deck p →* Perm X} {τ : deck p →* Perm Y}
    {f : ℍ → A X} (h : Oval t k D ε p ρ f)
    {i : A X → A Y} (di : Isometry i) (wi : WMap i)
    (eqv : ∀ γ z, i (f (γ.val z)) = run (τ γ) (i (f z)))
    (caps : ∀ z, Caps t.l t.u (i (f z)))
    (sum : ∀ γ x y, τ γ (x+y) = τ γ x + τ γ y) :
    Oval t k D ε p τ (i ∘ f) := by
  obtain ⟨g,c,span⟩ := CoverDepthLaw.has h.fleet
  have lip : LipschitzWith (Real.exp (D*k)).toNNReal (i ∘ f) := by
    simpa only [one_mul] using di.lipschitzWith.comp h.lip
  refine ⟨h.finite,h.two,h.fleet,sum,eqv,caps,lip, le_trans ?_ h.price⟩
  let o := Expo.shore g c
  obtain ⟨tf,ef⟩ := ArenaPricing.via_cash A o
    (show A.Hosts o ρ f from ⟨h.eqv, span h.lip⟩)
  obtain ⟨ti,ei⟩ := ArenaPricing.via_cash A o
    (show A.Hosts o τ (i ∘ f) from ⟨eqv, span lip⟩)
  exact le_of_eq (ei.trans (((Expo.FinitePricing.schedule o (A X)).embedding
    wi di tf ti).trans ef.symm))

lemma Oval.anchor [Facts]
    {ρ : deck p →* Perm X} {f : ℍ → A X} (h : Oval t k D ε p ρ f)
    {t' : Therm} {c : ℝ} (l : t'.l ≤ c) (u : c ≤ t'.u) :
    Oval t' k D ε p ρ (fun _ => A.anchor X c) := by
  let x := A.anchor X c
  obtain ⟨g,cg,span⟩ := CoverDepthLaw.has h.fleet
  have eqv (γ) : x = run (ρ γ) x := (run_anchor ..).symm
  have lip : LipschitzWith (Real.exp (D*k)).toNNReal (fun _ : ℍ => x) := by
    refine .of_dist_le_mul fun _ _ => ?_
    rw [dist_self]; positivity
  refine ⟨h.finite,h.two,h.fleet,h.sum,fun γ _ => eqv γ,fun _ => caps_anchor _ l u,
    lip,le_trans ?_ h.price⟩
  let o := Expo.shore g cg
  obtain ⟨tf,ef⟩ := ArenaPricing.via_cash A o
    (show A.Hosts o ρ f from ⟨h.eqv, span h.lip⟩)
  obtain ⟨_,ex⟩ := ArenaPricing.via_cash A o
    (show A.Hosts o ρ (fun _ => x) from ⟨fun γ _ => eqv γ, span lip⟩)
  have s := Expo.FinitePricing.schedule o (A X)
  exact (ex.trans (s.const x)).trans_le ((s.nonneg tf).trans_eq ef.symm)

end ShearCalibration

open ShearCalibration

variable [Digit] {A : Arena} {t : Therm} {k c ε : ℝ}

namespace ArchChart

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
  {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {u : T}

omit [Digit] in
lemma ringCount (hp : P.Punctured) :
    ∃ N, 2 ≤ N ∧ ∀ u,
      (SetLike.coe (P.U u))ᶜ.Finite ∧ (SetLike.coe (P.U u))ᶜ.ncard = N := by
  obtain ⟨D,_,_,p,-,inj,h⟩ := hp
  refine ⟨Nat.card D, Finite.one_lt_card, fun u => ?_⟩
  rw [show (SetLike.coe (P.U u))ᶜ = Set.range (fun d => p d u) by
    ext z
    rw [Set.mem_compl_iff, SetLike.mem_coe, h]
    simp [eq_comm]]
  exact ⟨Set.finite_range _, Set.ncard_range_of_injective (inj u)⟩

lemma CalibrationBudget.oval {E : ArchChart b} {K : Region}
    {f : P.Y → A (Keys I K)} {m : A (Keys I K)}
    (h : E.CalibrationBudget k t f m c ε) (hp : P.Punctured)
    (s : HyperbolicMarking P u) :
    Oval t k c ε s.p ((DigitWindows.ccontra (Word K)).comp (s.mon b)) (f ∘ s.loft.mark) := by
  obtain ⟨_,le,card⟩ := ringCount hp
  exact ⟨(card u).1, le.trans_eq (card u).2.symm, s.fleet,
    fun γ => map_add (DigitWindows.ccontraAdd (Word K) (s.mon b γ)),
    h.deck s, fun _ => h.caps _, h.lip s,h.price s⟩

end ArchChart

section
variable {ι : Type} [Fintype ι] {I : ι → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)]
  {T : Type} [TopologicalSpace T] {P : ι → MarkedLines T} {K : Region}
  {X Y C : Type} [Alphabet C]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]

namespace ArithmeticLayout

/-- The joint state at supplied vertex positions in each fiber,
attached to the fixed marker block. -/
def padJoint (e : Rack I K X Y C) (t : Therm)
    (f : ∀ i, (P i).Y → A (Keys (I i) K))
    (m : ∀ i, A (Keys (I i) K)) (x : ∀ i, (P i).Y) : A (X × Y) :=
  e.band (fun i => f i (x i)) m (A.anchor C t.l)

theorem padJoint_duet {P : MarkedLines T} {I : Type}
    (f : P.Y → A (Keys I K)) (m : A (Keys I K)) (x : Unit → P.Y) :
    (duetRack I K).padJoint t (P := fun _ => P) (fun _ => f) (fun _ => m) x =
      f (x ()) ⊠ m := by
  rw [padJoint, band, duetRack, solo_body, solo_echo]

variable [DecidableEq ι]

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem padJoint_update (e : Rack I K X Y C)
    (f : ∀ i, (P i).Y → A (Keys (I i) K))
    (m : ∀ i, A (Keys (I i) K)) (x : ∀ i, (P i).Y) (i : ι) (z : (P i).Y) :
    e.padJoint t f m (Function.update x i z) =
      e.window (fun j => f j (x j)) m (A.anchor C t.l) i (f i z) := by
  unfold padJoint window
  rw [show (fun j => f j (Function.update x i z j)) = _ from
    funext (Function.apply_update f x i z)]

end ArithmeticLayout

namespace ArchChart

variable [Facts]
  {b : ∀ i, MarkedBlock (P i) (I i)} {E : ∀ i, ArchChart (b i)}
  {f : ∀ i, (P i).Y → A (Keys (I i) K)} {m : ∀ i, A (Keys (I i) K)}
  (h : ∀ i, (E i).CalibrationBudget k t (f i) (m i) c ε)
  (e : Rack I K X Y C) (x : ∀ i, (P i).Y)

include h

theorem caps_joint : Caps t.l t.u (e.padJoint t f m x) :=
  e.caps_band t.le (fun i => (h i).caps _) (fun i => (h i).mark) (caps_anchor _ le_rfl t.le)

variable [DecidableEq ι]

/-- A bounded hit at a vertex. -/
theorem last_joint (hot : Bool) (i : ι) (rev : Bool) (j : I i)
    (g : ((b i).bell hot).Name) (hx : x i ∈ (P i).landing)
    {D : ℝ} (hd : c * (E i).gauge hot g (x i) ≤ D) :
    Last t D (e.padJoint t f m x) (e.padJoint t f m x)
      (e.hit hot i rev j (((b i).bell hot).note g (x i))) := by
  refine ⟨caps_joint h e x, caps_joint h e x, e.hit_add _ _ _ _ _, ?_⟩
  rw [padJoint, band, hit, dist_shearAt]
  exact ((h i).hit hot g _ hx rev j).trans hd

variable [CoverDepthLaw] [Expo.FinitePricing] [ArenaPricing] [A.Spry] [Alphabet X] [Alphabet Y]

/-- Price control on one slot in the joint system. -/
theorem oval_joint (i : ι) (hp : (P i).Punctured) {u} (s : HyperbolicMarking (P i) u) :
    Oval t k c ε s.p
      ((e.jointAt i).comp ((DigitWindows.ccontra (Word K)).comp (s.mon (b i))))
      (fun z => e.padJoint t f m (Function.update x i (s.loft.mark z))) := by
  have caps := caps_joint h e
  have base := (h i).oval hp s
  simp only [padJoint_update]
  refine base.map (e.isometry_window (fun j => f j (x j)) m (A.anchor C t.l) i)
    (wMap_window ..) ?_ ?_ (fun γ => e.jointAt_add (base.sum γ))
  · intro γ z
    simp only [Function.comp_apply, MonoidHom.comp_apply]
    rw [window_place, (h i).deck s γ z]
  · intro z
    specialize caps (Function.update x i (s.loft.mark z))
    rw [padJoint_update] at caps
    exact caps

lemma shortStepChain_excursion (hk : 1 ≤ k) (hot : Bool) (i : ι) (rev : Bool) (j : I i)
    (hp : (P i).Punctured) {u} (s : HyperbolicMarking (P i) u) (heq : s.atMark = x i)
    {D : ℕ} {v : I i → ℤ}
    (he : (E i).Excursion D s hot v)
    {C₁ : ℝ} (hc : 0 ≤ c) (hc' : c ≤ C₁) (hd : D ≤ C₁) (hle : c * D ≤ C₁) :
    BoundedStepChain t k C₁ ε (2 * D + 1) (e.padJoint t f m x) (e.padJoint t f m x)
      (e.hit hot i rev j v) := by
  obtain ⟨g,n,z,hn,hz,hy,rfl,hg,hp',hz'⟩ := he
  have forward := ((oval_joint h e x i hp s).mono hk hc' le_rfl).shortStepChain (v := z)
    (fun j => Skip.mono
      ⟨hp' _,hp' _,(hz' j).2, .inl (jump_of (hz' j).1)⟩ hd)
  rw [hz, show s.loft.mark s.start = _ from heq, Function.update_eq_self] at forward
  let y := s.loft.mark (z (Fin.last n))
  have turn := last_joint (D := C₁) h e (Function.update x i y) hot i rev j g
    (by rw [Function.update_self]; exact hy)
    (by rw [Function.update_self]; exact (mul_le_mul_of_nonneg_left hg hc).trans hle)
  rw [Function.update_self] at turn
  have loop := (forward.tail (.last turn)).trans (BoundedStepChain.reverse forward)
  rw [inv_one, one_mul,mul_one] at loop
  exact loop.mono (by omega)

lemma shortStepChain_set (hp : ∀ i, (P i).Punctured)
    (hk : 1 ≤ k) (hot rev : Bool)
    {D : ℕ} {M : Blocks I ℤ}
    (he : ∀ (i : ι) (j : I i), ∃ u, ∃ s : HyperbolicMarking (P i) u,
      s.atMark = x i ∧ (E i).Excursion D s hot ((M i).col j))
    {C₁ : ℝ} (hc : 0 ≤ c) (hc' : c ≤ C₁) (hd : D ≤ C₁) (hle : c * D ≤ C₁) :
    BoundedStepChain t k C₁ ε (tourBound (Sigma I) D) (e.padJoint t f m x) (e.padJoint t f m x)
      (e.soloist 1 hot rev M) := by
  change Trail _ _ _ _ (e.sweep hot (stop rev M))
  rw [stop,← sum_share,tourBound, ← Finset.card_univ]
  generalize (Finset.univ : Finset (Sigma I)) = r
  induction r using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,sweep_zero]
    exact .refl ..
  | @insert j _ hj ih =>
    obtain ⟨_,s,eq,exc⟩ := he j.1 j.2
    rw [Finset.sum_insert hj,sweep_add,share,← hit_eq_sweep, Finset.card_insert_of_notMem hj,
      add_mul, one_mul]
    exact ih.trans (shortStepChain_excursion h e x hk hot j.1 rev j.2 (hp _) s eq exc hc hc' hd hle)

end ArchChart
end

open LimitStates MovingFlags

lemma chop_bytes [CyclicCoordinates.Claims] (I : Type) [Finite I] (K : Region) :
    (carrySet (K.chop I 0)).ncard ≤ 2 ^ Nat.card I :=
  DigitBand.Parts.byte _

namespace ArchChart

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
  {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I}
  {α : Type} {B : Batch α}

/-- Endorsement via excursion sprints. -/
theorem Solvent.endorses [Facts] [CyclicCoordinates.Claims] [CoverDepthLaw] [ArenaPricing] [Expo.FinitePricing]
    {thermal : Arena → ℝ → Prop} (wr : ShortRecovery thermal)
    {k : LogScale B.U} {E : ArchChart b}
    {f : Bank B P I} {m : Note B I}
    (h : E.Solvent k t f m)
    (ht : ∀ᶠ j in B.U, (B.arena j).Spry ∧ thermal (B.arena j) (k.height j))
    (hp : P.Punctured) :
    E.Endorses k t f := by
  intro R D ε he
  obtain ⟨c,hw,hc⟩ := (h.often.and (eventually_ge_atTop 0)).exists
  let S := fun _ : Unit => I
  obtain ⟨δ,hd,enter⟩ := wr (AllReal S) t (tourBound (Sigma S) D)
    (trillBound S D) R (max (max c D) (c * D)) _ he
  have returns := playing_distance (I := S) (m := fun _ => m)
    (fun _ => h.played) (chop_bytes _) 0 _ hd
  filter_upwards [k.grows.eventually enter, ht, k.grows.eventually (eventually_ge_atTop 1),
    hw _ hd, returns] with j pay hotArena hk wallet rt K wk u s hot M det bd exc
  let e := duetRack I K
  have tr : IdealAlignment (I := S) (fun _ => M) D := ⟨fun _ => det, fun _ => bd⟩
  have vol : oppositeVolume I K hot = ShearCalibration.dim (AllReal S) K 0 hot := by
    unfold oppositeVolume ShearCalibration.dim
    cases hot
    · exact width_congr (duetRack I (K.high 0)).flat.toEquiv
    exact width_congr (duetRack I (K.low 0)).flat.toEquiv
  rw [vol]
  refine pay hotArena.2 wk hot K (e.tabulate 1) e.flat.toEquiv 0 _
    (tr.made e 1 hot false) (by rw [← soloist_inv]; exact tr.made e 1 hot true)
    _ _ ((wallet K).caps _) ((wallet K).mark) ?_ ?_
  · have := hotArena.1
    rw [← padJoint_duet (t := t) (f j K) (m j K) (fun _ => s.atMark)]
    exact shortStepChain_set (E := fun _ => E) (fun _ => wallet K) e (fun _ => s.atMark)
      (fun _ => hp) hk hot false (fun _ i => ⟨_,s,rfl,exc i⟩) hc
      ((le_max_left ..).trans (le_max_left ..))
      ((le_max_right ..).trans (le_max_left ..))
      (le_max_right ..)
  · intro G
    specialize rt K (duetRack I K) 0 le_rfl le_rfl G
    rw [bill, zero_add, duetRack, solo_echo] at rt
    exact rt

end ArchChart

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
