module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Breeze

/-!
# Far weather reuse: the geometry and original weather license
over the station scene pay another campaign with the same colors,
even across a lag between venues.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Stereo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}
variable {I : Type} {P : Solo.Stay W} {t : Terrain P.l fun _ => a}

structure Haze (t : Terrain P.l fun _ => a)
    (U : UFrame I) (T : I → Terrain P.l fun _ => a) (lag : Terrain P.l fun _ => a) :
    Prop where
  shades : lag.colors = t.colors
  fit : lag.Fits P.face
  climate : Terrain.Climate U P.face T lag
  fits : ∀ᶠ i in U.f, (T i).Fits P.face
  colors i : (T i).colors = t.colors
  side i : (T i).side = t.side
  tag i x z : (T i).venue.tag x = (T i).venue.tag z

variable {U : UFrame I} {T : I → Terrain P.l fun _ => a} {lag : Terrain P.l fun _ => a}

lemma Haze.season (h : Haze t U T lag) : Terrain.Season U P.face T :=
  ⟨h.fits,_,h.fit,h.climate⟩

lemma Haze.reindex (h : Haze t U T lag) {J : Type} {V : UFrame J} (e : V.Reindex U) :
    Haze t V (T ∘ e) lag where
  shades := h.shades
  fit := h.fit
  climate := h.climate.pullFamily e.tendsto
  fits := e.tendsto.eventually h.fits
  colors _ := h.colors _
  side _ := h.side _
  tag _ := h.tag _

variable {θ : Tune P.l a} {j : ℚ}

lemma Haze.price (h : Haze t U T lag) :
    (θ.dial j).price lag = (θ.dial j).price t := by
  funext x
  unfold Oasis.Dial.price Oasis.Dial.patch
  rw [h.shades]
  rfl

lemma Haze.sched (h : Haze t U T lag) :
    (fun i => (T i).sched) = fun _ => t.sched := by
  funext i
  unfold Terrain.sched
  rw [h.colors, h.side]

variable [VelocityKit.{0}]

variable {t' : Terrain P.l fun _ => a}

lemma Haze.shadow (h : Haze t' U T lag) (s : P.Scene t θ j D)
    (c : ∀ x ∈ P.face, t'.colors x = t.colors x) : θ.Sky D U P.face T lag := by
  have L := c _ (s.sky.sub θ.left_mem)
  have R := c _ (s.sky.sub θ.right_mem)
  refine
    { s.sky with
      fit := h.fit
      climate := h.climate
      fits := h.fits
      sync := .of_forall fun i => ?_
      mild := ?_
      velocity := ?_ }
  · refine ⟨?_,h.tag i _ _⟩
    rw [h.colors,L,R]
    exact s.sky.sync.exists.choose_spec.1
  · intro x hx
    rw [h.shades,c _ (s.sky.sub hx)]
    exact s.sky.mild _ hx
  · exact ⟨by rw [h.shades,L]; exact s.sky.velocity.1,s.sky.velocity.2⟩

omit [VelocityKit] in
lemma reflected_fit (h : (P.pulp t).Fits)
    (c : ∀ x ∈ P.face, t'.colors x = t.colors x) (f : t'.Fits P.face) :
    (P.pulp t').Fits :=
  ⟨h.nonempty,f,h.price,fun a ha => by
    change t'.sched.relative _ - P.sched.relative _ = S.clock.shift P.offset 0
    have e : t'.sched.relative a = t.sched.relative a := by
      unfold Schedule.relative
      rw [show t'.sched.color a = t.sched.color a from c a ha]
    rw [e]
    exact h.displacement a ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
