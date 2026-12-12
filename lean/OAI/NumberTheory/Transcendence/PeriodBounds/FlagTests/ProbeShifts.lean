module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ProbeTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.RationalTests
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.GeneratorLimits

/-!
# Sliding probes

Adapts Conjecture.Template.Bin, especially heat_slide and slide_scene
(inline since only a few lines).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open ExactCosts Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Tensor
open GHZ (Tile)
open SectorLimits (FiniteEdge)

variable {v : RPlace}

private def movePrice (z : Plane) {t : ℝ} : (f : ValuationType) → f.Price t → f.Price t
  | .arch, P => Thermal.translate P z
  | @ValuationType.frost _ _, P => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.translate P z

private lemma costMove {X : Type} [Finite X] [Nonempty X]
    (z : Plane) {t : ℝ} (f : ValuationType) (P : f.Price t) (L : Layout Plane X) (x : X → ℂ) :
    f.cost (movePrice z f P) L x = f.cost P (L.map (z + ·)) x := by
  cases f
  · exact Thermal.translate_ρ ..
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.translate_ρ ..

private lemma matchesMove (z : Plane) {t : ℝ} (f : ValuationType) (P : f.Price t) (Q : Warm v t)
    (h : Matches f P Q) :
    Matches f (movePrice z f P) (Q.translate z) := by
  intro X _ _ L x
  rw [costMove,h,Warm.translate_ρ]

section

variable {X : Type} [Fintype X] [Nonempty X] (p q : Tile X) (k y s : ℝ)

private abbrev moved (o : Wheel) (z : Plane) : Wheel :=
  { o with price := movePrice z o.fire o.price }

private lemma bid_move (o : Wheel) :
    bid (p.slide k) (q.slide k) ((p.slide k).box (q.slide k) (k+y)) s o =
      bid p q (p.box q y) s (moved o (wall k)) := by
  let b := (p.slide k).box (q.slide k) (k+y)
  refine tendsto_nhds_unique ?_ (Wheel.tends_fee ..)
  refine (o.tends_displaced _ k).congr fun h => ?_
  rw [Wheel.fee, Wheel.face, dite_eq_left (inferInstance : Nonempty X)]
  change _ = Real.log (o.fire.cost (movePrice (wall k) _ _)
    ((p.box q y).dst.scene (o.side.hub h) X) _) - _
  have hw (a) : wall k + wall a = wall (k+a) := by ext i; fin_cases i <;> simp
  have hl : wall k + o.side.hub h = loc (o.side.sign * h) k := by ext i; fin_cases i <;> simp
  rw [costMove, show ((p.box q y).dst.scene (o.side.hub h) X).map (wall k + ·)
      = b.dst.scene (loc (o.side.sign*h) k) X by
    simp [PortLayout.scene, PortLayout.bank, GHZ.Bin.std, b, PortLayout.prod, PortLayout.atom,
      Tile.slide, Layout.map_prod, Layout.map_atom, ← Layout.map_comp, hl, hw, Function.comp_def]]
  rfl

lemma pane_slide (a : AddCommGroup X) (b t : ℝ) :
    (pane a b t).slide k = pane a (k+b) (k+t) := by
  simp only [pane,add_le_add_iff_left]
  split <;> simp [Tile.curtain, Tile.slide, Tile.showGen, triple, PortLayout.prod, PortLayout.atom,
    Layout.map_prod, Layout.map_atom]

variable [FiniteEdge] (hp : InMat ⊥ p.gen.mat) (hq : InMat ⊥ q.gen.mat) (d : Side) (m : Mount v)
include hp hq

lemma ask_slide {t : ℝ} (Q : Warm v t) :
    ask (p.slide k) (q.slide k) ((p.slide k).box (q.slide k) (k+y)) d s m Q =
      ask p q (p.box q y) d s m (Q.translate (wall k)) := by
  rw [ask_heat _ _ _ _ hp hq, ask, bid_move]
  exact bid_heat _ _ hp hq _ (matchesMove _ _ _ _ (m.agrees Q))

open scoped EmbeddingLaw

lemma mean_slide {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {S : Set RPlace} (D : Roof K S) (hv : v ∈ S) {t} (ht : 0 < t) :
    mean (p.slide k) (q.slide k) ((p.slide k).box (q.slide k) (k+y)) d s m D hv ht =
      mean p q (p.box q y) d s m D hv ht := by
  rw [mean_sky (p := p.slide k) (q := q.slide k) _ _ _ _ hp hq, mean_sky _ _ _ _ hp hq]
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  simp only [ask_slide _ _ _ _ _ hp hq]
  rw [← integral_map (Warm.continuous_translate _).measurable.aemeasurable
    (ask_measurable _ _ _ _ hp hq).aestronglyMeasurable, ((D.sheet _ ht).kind _ hv σ).invariant]

end

namespace Scope

variable [ColdSwitchLaws] [Slate] {ι : Type} {D : ι → Tensor.Flat.Profile} (w : Scope ι D v) {X : Safe w.mood}

lemma steady (h : X.Warm) (c : Screen.Color X) : w.Steady h c := by
  intro x y z g r
  let k i := g*w.mood.step i
  let P a := w.probe h c x a
  let Q a := w.probe h c (x+g) (a+g)
  have eq a i : (Q a).t.tile i = ((P a).t.tile i).slide (k i) := by
    change pane (c i) ((x+g)*_) ((a+g)*_) = (pane (c i) (x*_) (a*_)).slide _
    unfold k
    rw [pane_slide,← add_mul,← add_mul,add_comm x,add_comm a]
  have hk : Cap w.b.U (fun i => |k i| / w.mood.step i) := by
    exact (Cap.const |g|).of_le fun i => (Track.abs_shift_step w.mood i g).le
  refine tendsto_nhds_unique ?_ (w.loss_mean (P y) (P z) r (.zero ..))
  refine (w.loss_mean (Q y) (Q z) r (.make _ _ _ hk)).congr fun i => ?_
  let bill (a b : Tile (X i)) s :=
    a.ice b s r (D i) (w.n.side i) -
      (w.pay i).E (ask a b (a.box b s) (w.n.side i) r w.m)
  change bill ((Q y).t.tile i) ((Q z).t.tile i) (k i)
    = bill ((P y).t.tile i) ((P z).t.tile i) 0
  rw [← add_zero (k i),eq,eq]
  unfold bill
  rw [Tile.ice_slide _ _ _ _ _ (w.snow.tight i) (w.snow.conic i),
    (w.pay i).slide ((P y).lit i).rat ((P z).lit i).rat]

open Trial

lemma data (bridge : w.Bridge) (L : ℕ) [Fact L.Prime] (ha : w.m.fire.Allows L) (c : Code) :
    let f i (q : w.Slip i) := fine L (D i) (w.b.step i) (w.n.side i) c w.m q
    (∀ i, (w.pay i).spends (f i)) ∧
      Tendsto (fun i => (w.pay i).E fun q => |f i q|) w.b.U (𝓝 0) := by
  obtain ⟨r,x,y,z,s⟩ := c
  let a := ink L w.mood r
  have hx := warm L (m := w.mood) ha r
  intro f
  have e : f = w.gain (w.probe hx a x y) (w.probe hx a x z) (.zero ..) s := by
    ext i q
    -- Stage this identity to keep definitional equality checks light.
    let slip (b d : Tile (Labels L r (w.b.step i))) :=
      b.ice d 0 s (D i) (w.n.side i) -
        bid b d (b.box d 0) s (w.m.wheel q (w.n.side i))
    exact Eq.trans (Eq.refl (slip (tile L r _ x y) (tile L r _ x z)))
      (Eq.refl (slip ((w.probe hx a x y).t.tile i) ((w.probe hx a x z).t.tile i)))
  rw [e]
  exact ⟨(w.returns (w.probe hx a x y) (w.probe hx a x z) s).spends,
    w.loss_zero _ _ _ (.zero ..) (w.no_loss' hx a bridge (w.steady hx a) x y z s)⟩

end Scope
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
