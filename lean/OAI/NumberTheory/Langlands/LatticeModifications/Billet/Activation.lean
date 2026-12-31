module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Frost
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Seasoning
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Academy
## Legality
## Activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

variable {L : Lineup W R}

namespace Lineup
variable {X : Col → S.clock.Color} {f : Face}

omit [Serre.Available]

omit [VelocityKit] in
lemma Ready.fits (ready : L.Ready) (d)
    (col : ∀ c ∈ f, S.clock.Strict (L.a.order false) (X c) ∧
      S.clock.Spread (Real.log (L.donor d).p) (X c)) :
    Terrain.Fits f (L.t X d) := by
  have pf : ‖Tilt.pFlat (L.donor d).p‖ < 1 := by
    rw [Tilt.norm_pFlat]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (L.donor d).p.property.one_lt)
  have h : Terrain.Legal f (L.t X d) :=
    ⟨fun _ _ => ⟨L.neutral d,.inl ready.ordinary⟩,
      fun _ _ _ => ⟨Tilt.pFlat _, pf, rfl⟩, col⟩
  exact ready.ramp d ready.ordinary h

lemma Ready.sent (ready : L.Ready) (t : L.Trip f X) : (L.pack f X).Sent := by
  refine ⟨t.hydrated, fun d => ⟨t.nonempty,ready.fits d (t.colors d),rfl,?_⟩⟩
  intro a _
  change (L.t X d).sched.relative a - (L.t X d).sched.relative a = S.clock.shift 0 0
  rw [sub_self]
  funext j
  rcases j with ⟨(_|_),_⟩ <;> exact (zero_add (0:ℝ)).symm

end Lineup

open _root_.Filter Notary

variable {D : Daylight S} {r : Reservoir} {c : Census}

structure Faculty (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  treaty : Treaty D W.good
  pay {o : Outpost W.bg} (l : S.Scope o.p) :
    W.good o l → Bonded o D (c.emblem l) ∧ Abundant o D (c.emblem l)
  fuel (a : Donor W) : Moray.Fuel D r c a.out a.l

namespace Exhibit
variable {m} {e : Exhibit L m} {b : e.Tokens} {Y : L.Caches}
  {v : S.FanMap}
  {h : Face} {X : Col → S.clock.Color}

omit [Serre.Available] in
private lemma rowWin {z : Col → S.clock.Color} {f} {I : Type} {U : UFrame I}
    {A : Badges} {a} {x} (d)
    (fit : Terrain.Fits f (L.t z d)) (on : Terrain.On U f A a)
    (w : ((L.pack f z).row d).Wins U A a x) :
    ((L.pack f z).row d).run.Wins U (L.t z d) a A x := by
  have proof : ((L.pack f z).row d).run.Works U :=
    .of_forall fun _ => Mission.valid_stationary ..
  have live := proof.live (fit.legal.climate (.of_forall fun _ => rfl)) on
  exact (live.pass_iff x).mp (Legation.Row.wins_iff.mp w)

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Serre.Available] in
private lemma hub (f : Face) (j : ℕ) : ∃ c : Col, c.1 = j ∧ c ∉ f := by
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset (f.image Prod.snd)
  exact ⟨(j,k),rfl, fun h => hk (Finset.mem_image_of_mem _ h)⟩

def Parcel (e : Exhibit L m) (b : e.Tokens) (Y : L.Caches) (v : S.FanMap) : Prop :=
  ∃ (M : Type) (_ : Countable M) (g : ∀ d, Gem (L.g d) M),
    (∀ d, (g d).Cut ((e.salon b Y d).pantry.L.toll v) (e.salon b Y d).pantry.Y) ∧
    ∀ p, ∃ i, (v.mask i).carrier.Nonempty ∧ ∃ x,
      ∀ d, (g d).pose p = e.point x d ∧ (g d).foot p = v.foot _ i

/-- Issue using prescribed gems and seasoning. Thus one can repeat with
these same mints when changing roster in a sector. -/
theorem ship (ready : L.Ready) (faculty : Faculty W D r c)
    (good : e.Good) (stock : ∀ d, (e.salon b Y d).Stock r)
    (trip : L.Trip h X) (bright : e.Bright h X) (fm : v.front ⊆ e.market)
    {M : Type} [Countable M] (g : ∀ d, Gem (L.g d) M)
    (u : Seasoning (L.a.order false))
    (cut : ∀ d, (g d).Cut ((e.salon b Y d).pantry.L.toll v) (e.salon b Y d).pantry.Y)
    (typed : ∀ p, ∃ i, (v.mask i).carrier.Nonempty ∧ ∃ x,
      ∀ d, (g d).pose p = e.point x d ∧ (g d).foot p = v.foot _ i) :
    ∃ s : Silverware L.seat M, ∀ (d : R) {f j K}, f ⊆ h →
      Cove (L.g d) K (L.t X d) f j →
      ((L.pack h X).pulp d).Polish D r c
        (e.salon b Y d).pantry K f j v ⟨g d, u.thrum _ rfl⟩ s := by
  have := ready.attained
  have := ready.independent
  let P d := (e.salon b Y d).pantry
  let A d : Coffer (L.g d) M := ⟨g d, u.thrum _ rfl⟩
  let s : Consulate S L.seat.sys R M :=
    ⟨X, fun _ => h, fun d => (L.donor d).out, L.turn, fun d => (L.donor d).l,
      L.g, fun d => (P d).district D v, A, u.hue⟩
  have fit (d : R) (f : Face) (w : Lift) (sub : f ⊆ h) (j : Face) :
      Terrain.Fits j (L.t (s.swatch f w) d) := by
    apply ready.fits d
    intro k _
    unfold Consulate.swatch; split
    next i => exact trip.colors d k (sub i)
    refine ⟨u.strict w, ?_⟩
    have five : (5:ℝ) < ((L.donor d).p:ℕ) := by exact_mod_cast (L.donor d).l.large
    have big : (1:ℝ) < Real.log ((L.donor d).p:ℕ) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    intro i j k l
    change u.hue w _ - u.hue w _ < _
    exact lt_trans (sub_lt_self _ (u.short w _).1)
      ((u.short w _).2.trans (by linarith))
  have fund : s.Funded D (fun d => c.emblem (s.l d)) := by
    refine ⟨ready.leg,ready.finite,inferInstance,
      (fun d => (faculty.fuel (L.donor d)).sound (stock d).valid v),cut,?_,
      (fun _ _ _ => rfl),
      (fun d f w sub j => fit d f w sub j),?_⟩
    · intro d d' p
      obtain ⟨i,-,x,K⟩ := typed p
      have key (a : R) : v.mask i = ((g a).foot p).mask := by
        rw [(K a).2]; rfl
      exact (key d).symm.trans (key d')
    · intro d d' f j w slots sub _
      obtain ⟨cb,slot,free⟩ := hub f j
      have sip : L.Sip h X (insert cb f) (s.swatch f w) :=
        ⟨_,_,_,sub,by rw [slot,slots], free,u.rat w,u.short w,u.strict w,rfl,
          fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
      refine ⟨_,slot,ite_eq_right free,?_,?_⟩
      · intro I U B z sl on _
        obtain ⟨x,wins⟩ := trip.arid _ _ sip U B z ⟨on,by simp [sl]⟩
        exact ⟨x,rowWin d (fit d f w sub _) on (wins d),
          rowWin d' (fit d' f w sub _) on (wins d')⟩
      · intro p
        obtain ⟨i,⟨offset,off⟩,x,K⟩ := typed p
        have label : v.base i ∈ e.market := by
          simpa using good.tides offset⁻¹ (fm (Set.mem_iUnion.mpr ⟨i, offset, off, rfl⟩))
        obtain ⟨t,z,a,a'⟩ := bright x _ label _ _ sip d d'
        have step (d) (h : L.Sees _ (s.swatch f w) (e.point x) (v.base i) z d) :
            s.Hears d f w cb p z := by
          obtain ⟨j,pose,cash,k⟩ := h
          refine ⟨_,pose.trans (K d).1.symm, cash.trans ?_, k⟩
          change _ = ((g d).foot p).base
          rw [(K d).2]
          rfl
        exact ⟨_,_,step _ a, step _ a'⟩
  obtain ⟨o,k,sm⟩ := frost (H := fun l => c.emblem l)
    faculty.treaty (fun _ l => faculty.pay l) s (fun d => W.good_o _ _ (L.donor d).strong _) fund
  refine ⟨⟨o,k⟩, ?_⟩
  intro d f j K sub cove
  have gate : (P d).Gate r K (L.t X d) f j := ⟨cove,(stock d).valid⟩
  have hue : s.Branded d f (L.t X d) := ⟨sub, fun _ _ => ⟨rfl,rfl⟩⟩
  have fuel := faculty.fuel (L.donor d)
  refine ⟨⟨inferInstance,cut d,sm.grant.made, ⟨gate,?_⟩, ?_, ?_⟩, ?_⟩
  · intro I U _ _ berth
    exact (sm.grant.paid d (.of_forall fun _ => hue) (gate.campaign fuel berth v)).1
  · intro I U _ _ berth N z sh n
    exact (sm.grant.paid d (.of_forall fun _ => hue) (gate.campaign fuel berth v)).2 sh n
  · intro I U _ _ berth _ _ _ _ tier live pos m
    exact sm.wage d (.of_forall fun _ => hue) (gate.campaign fuel berth v) tier live pos m
  · intro I U _ _ berth _ _ op pos m
    exact sm.wide d (.of_forall fun _ => hue) (gate.campaign fuel berth v) op pos m

theorem issue (ready : L.Ready) (faculty : Faculty W D r c)
    (good : e.Good)
    (stock : ∀ d, (e.salon b Y d).Stock r)
    (parcel : ∀ v, e.Parcel b Y v) :
    e.Emerald D r c b Y where
  stock := stock
  bills {h X} trip bright v fm := by
    obtain ⟨u⟩ := seasoning_exists (L.a.nodup false)
    obtain ⟨M,_,g,cut,typed⟩ := parcel v
    obtain ⟨s, p⟩ := ship ready faculty good stock trip bright fm g u cut typed
    exact ⟨M, fun d => ⟨g d, u.thrum _ rfl⟩, s, typed, fun d _ _ _ a b => (p d a b).silver⟩

end Exhibit

end OAI.NumberTheory.Langlands.LatticeModifications.Billet
