module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Flux
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Woof.Retie
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunburst

/-!
# Bonfire: packed array of lit capsules

Use the workers of a bare frame (`Years.plan`); the worker year
reservations are literal even after reindexing. The only part not
issued yearwise is speed. Choose any speed slow enough to light
each capsule. If a flame burns for almost all rows of a sample,
it burns for the whole even when the speed is not slow:
peer-testing of paid motions across rows suffices to license.
Thus one can light on both levels. Similarly with the same
speeds on one frame and its exact repetition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open PIT Supply Emission

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {d : Deck U}
  {σ : Type}

/-- Scheduling the bonfire needs no ultrafilter. -/
def spool (t : Narrow x) (F : Face) (m : T.Records) (s : ℕ → ℕ)
    (f : σ → Fee) (w : σ → ℕ) (k : σ → I → ℕ) :
    Forge.Wheel (t.works F m s ∘ f) :=
  fun i => (t.works F m s (f i)).pack (x.plan m) (w i) F (.any _) (k i)

structure Fire (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ)
    (m : T.Records) (s : ℕ → ℕ)
    (f : σ → Fee) (w : σ → ℕ) (k : σ → I → ℕ) : Prop where
  ready (i) : (t.works F m s (f i)).Ready (m.station U F) (.any _)
    (t.decree U F a m).roles (t.spool F m s f w k i)
  candle (i) : (t.works F m s (f i)).Candle (m.station U F)
    (t.duo F a m) (head F a) (f i).pace
    ((t.works F m s (f i)).footprint (x.plan m) (w i) F) (k i)

variable {t : Narrow x} {f : σ → Fee} {w : σ → ℕ} {k : σ → I → ℕ}

lemma Fire.ok
    (r : t.Fire U F a m s f w k)
    (g : t.Backed U F a m b s)
    (l : ∀ i, (f i).Live F a) (e : Function.Injective w) :
    (t.spool F m s f w k).Ok (t.decree U F a m) (fun i => (f i).pace) where
  deploy i :=
    ⟨r.ready i,chandler_axis (l i), fun p hp q hq =>
      Or.inr ((r.candle i).endorsed p hp q hq)⟩
  disj _ _ n := g.choose_spec.age.plan_sound.inj.mono fun j h =>
    (x.plan m j).disjoint_foot h (e.ne n) _ _ _ _

variable [Serre.Available.{0}] [Service]

lemma Backed.fire (g : t.Backed U F a m b s)
    (l : ∀ i, (f i).Live F a) (w : σ → ℕ) :
    ∃ k, t.Fire U F a m s f w k := by
  have z := g.choose_spec
  have plan := z.age.plan_sound
  have cap (i) := (t.works F m s (f i)).footprint_reserve plan (w i)
  have pack (i) := Woof.slow_pack (a := t.works F m s (f i)) (t := w i)
    plan (l i).white.supports (l i).white.nonneg (z.stocks _ _)
  choose k _ h using fun i =>
    ((pack i).and (z.candles g.life.peer (l i) _ (cap i))).exists
  exact ⟨k,fun i => (h i).1,fun i => (h i).2⟩

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

def cord (π : (W.bind Z).Reindex U) : Woof I W H where
  inner := Z
  toYear := π.piece

lemma Backed.fire_of_rows (g : t.Backed U F a m b s)
    (π : (W.bind Z).Reindex U)
    (rows : ∀ᶠ j in W.f, (t.pull (π.piece j)).Fire (Z j) F a (m.pull (π.piece j)) s
      f w (fun i => k i ∘ π.piece j)) :
    t.Fire U F a m s f w k := by
  have hold : (cord π).Holds (m.station U F).U :=
    ⟨π.eventually_iff.symm.trans W.eventually_bind⟩
  have z := g.choose_spec
  constructor
  · intro i
    apply hold.ready
    · exact (t.works F m s (f i)).usage_footprint z.age.plan_sound (w i)
    · exact rows.mono fun j r => r.ready i
  · intro i
    apply (hold.relays z.aboard.toAdjusted z.lit.pledge.rates g.life.peer).candle hold
      (fun _ _ => .of_forall fun _ => rfl)
    exact rows.mono fun j r => r.candle i

lemma spread_fire {π : (W.bind Z).Reindex U}
    (h : Spread π b s F a t m) (l : ∀ i, (f i).Live F a) (w : σ → ℕ) :
    ∃ k, t.Fire U F a m s f w k ∧
      ∀ᶠ j in W.f, (t.pull (π.piece j)).Fire (Z j) F a (m.pull (π.piece j)) s
        f w (fun i => k i ∘ π.piece j) := by
  choose! y q using fun j v => Backed.fire (t := t.pull (π.piece j))
    (U := Z j) (m := m.pull (π.piece j)) (b := b.pull (π.piece j)) (s := s) v l w
  let f₀ := Equiv.ofBijective _ h.bij
  let y' := fun i (z : Sigma H) => y z.1 i z.2
  let k := fun i x => y' i (f₀.symm x)
  refine ⟨k, ?_⟩
  refine (fun c => ⟨h.left.fire_of_rows π c,c⟩) ?_
  filter_upwards [h.right] with j v
  have eq : (fun i => k i ∘ π.piece j) = y j := by
    funext i x
    exact congrArg (y' i) (f₀.symm_apply_apply ⟨j,x⟩)
  rw [eq]
  exact q j v

lemma Fire.again {J : Type} {V : UFrame J} {ν : V.Reindex U} (copies : Copies ν)
    (r : t.Fire U F a m s f w k)
    (g : (t.pull ν).Backed V F a (m.pull ν) (b.pull ν) s) :
    (t.pull ν).Fire V F a (m.pull ν) s f w (fun i => k i ∘ ν) := by
  cases copies
  exact g.fire_of_rows (.id _) (.of_forall fun _ => r)

open Probe

abbrev stagebook (F : Face) (s : ℕ → ℕ) (σ : Type) :=
  Line ℚ (fun _ : σ => F.light s)

section

variable [Finite σ]

def program (t : Narrow x) (F : Face) (m : T.Records) (s : ℕ → ℕ)
    (f : σ → Fee) (w : σ → ℕ) (k : σ → I → ℕ) :
    Abacus (x.machine m) ℚ (stagebook F s σ) :=
  paid f (t.spool F m s f w k) (x.scenery.stamp m F)

omit [Serre.Available.{0}] [Service] in
lemma retake_program {J : Type} (ν : J → I) :
    (t.program F m s f w k).retake ν =
      (t.pull ν).program F (m.pull ν) s f w (fun i => k i ∘ ν) := by
  let g : Entry I ℚ →+ Entry J ℚ :=
    { toFun := fun x => x.retake ν
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have eq : (fun l : stagebook F s σ => g (Atlas.tag 0 (dial f) l.level)) =
      fun l => Atlas.tag 0 (dial f) l.level := by
    funext
    simp only [Atlas.tag,zero_add,map_sum]
    rfl
  exact congrArg (fun x => Abacus.mk _ (Ruler.mk _ x)) eq

variable [Forge.DialLaw]

abbrev Valid (t : Torches x p) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)
    (f : σ → Fee) {u : σ → ℕ} (A : Abacus (x.machine m) ℚ (Line ℚ u)) :=
  A.Valid (t.bill U F a m) (Fee.stencil F f) 1 (.id _)

omit [Service] in
lemma Fire.valid
    (r : t.Fire U F a m s f w k)
    (g : t.Backed U F a m b s)
    (l : ∀ i, (f i).Live F a) (e : Function.Injective w) :
    t.Valid U F a m f (t.program F m s f w k) :=
  Paid.valid (r.ok g l e) g

lemma copy_program {J : Type} {V : UFrame J} {ν : V.Reindex U}
    (copies : Copies ν) (h : t.Backed U F a m b s)
    (g : (t.pull ν).Backed V F a (m.pull ν) (b.pull ν) s)
    (l : ∀ i, (f i).Live F a) :
    ∃ A : Abacus (x.machine m) ℚ (stagebook F s σ), t.Valid U F a m f A ∧
      (t.pull ν).Valid V F a (m.pull ν) f (A.retake ν) := by
  obtain ⟨w,e⟩ := Countable.exists_injective_nat σ
  obtain ⟨_,r⟩ := h.fire l w
  refine ⟨_,r.valid h l e,?_⟩
  rw [retake_program]
  exact (r.again copies g).valid g l e

lemma spread_program {π : (W.bind Z).Reindex U}
    (h : Spread π b s F a t m) (l : ∀ i, (f i).Live F a) :
    ∃ A : Abacus (x.machine m) ℚ (stagebook F s σ), t.Valid U F a m f A ∧
      ∀ᶠ i in W.f, (t.pull (π.piece i)).Valid (Z i) F a (m.pull (π.piece i)) f
        (A.retake (π.piece i)) := by
  obtain ⟨w,e⟩ := Countable.exists_injective_nat σ
  obtain ⟨_,r,u⟩ := spread_fire h l w
  refine ⟨_,r.valid h.left l e,?_⟩
  filter_upwards [h.right,u] with i g v
  rw [retake_program]
  exact v.valid g l e

lemma wide_program {u : ∀ i, (p i).Shade (x i).lamp}
    (h : t.Backed U F a m b s)
    (g : (t.wide u).Backed U F a m b s)
    (l : ∀ i, (f i).Live F a) :
    ∃ A : Abacus (x.machine m) ℚ (stagebook F s σ), t.Valid U F a m f A ∧
      (t.wide u).Valid U F a m f A := by
  obtain ⟨_,z,y⟩ := (h.choose_spec.factory h.life.peer l).same
    (g.choose_spec.factory g.life.peer l).backs h.basic rfl
  exact ⟨_,Paid.valid z h,Paid.valid y g⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
