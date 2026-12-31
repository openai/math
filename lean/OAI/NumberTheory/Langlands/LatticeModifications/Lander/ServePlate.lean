module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.OpenPantry
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Delicious
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Calories

/-!
# Exact single slot calories at a stationary terrain

A special case of heat transfer, using identity cruises.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

open Supply Vacuum Filter Costume Emission
open Kiln Dust Cuisine
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {I : Type} {U : UFrame I}
  {P : Plate l E s} {q : Fuel}
  {t : Terrain l y} {d : Deck U} {m : (s.theme I).Records} {f g : Face}


private lemma slice_cont {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (h : α → β → ℝ) (a : α) (cont : Continuous (fun z : α × β => h z.1 z.2)) :
    Continuous (h a) :=
  cont.comp ((continuous_const (y := a)).prodMk continuous_id)

private lemma forecast (sub : g ⊆ f) {i} (slot : g.slots = {i}) :
    ForecastVolume t f g 1 (t.volume g i) where
  continuous := slice_cont (fun u => S.clock.canvas g u i) (t.palette g)
    (S.clock.continuous_canvas g i)
  predicts {z} hz := by
    have e : restrict z i = z := by
      funext a
      by_cases h : a.1 = i
      · exact ite_eq_left h
      have n : a ∉ g := by
        intro ha
        have : a.1 ∈ g.slots := Finset.mem_image_of_mem _ ha
        rw [slot] at this
        exact h (Finset.mem_singleton.mp this)
      simp [restrict, hz _ n]
    rw [slot, Finset.prod_singleton, e, div_one]
    exact t.volume_smaller _ hz sub

private lemma climate (fit : Terrain.Fits f t) :
    Terrain.Climate U f (fun _ => t) t where
  toLegal := fit.legal
  venue := fun _ _ _ _ => Eventually.of_forall fun _ => by
    rw [sub_self]
    exact zero_mem _
  side _ _ := Eventually.of_forall fun _ => rfl
  colors _ _ := tendsto_const_nhds

variable [SprintKit] [Thermostat] [ChartKit] [ShopFloorKit] [VacuumKit]

/-- Stationary positive checks, at a face with a single slot. -/
public theorem Pantry.serve (o : Pantry P q) (docks : P.Docks)
    (scale : (P.ask t).scale = q.regulator t.sched)
    {W : I → ℝ} (wide : ∀ᶠ j in U.f, 1 ≤ W j)
    (ok : (P.film.patch (fun _ => t)).OK d m)
    (h : d.Under f) (fit : Terrain.Fits f t)
    (cov : d.Covers g) {i} (slot : g.slots = {i}) :
    Positive U m.kit g m.scale (((P.film.years W).machine m).book)
      (fun j => ((P.film.years W).lamp m j).cost) (t.volume g i) ∧
    ∀ z, g.White z → 0 < t.volume g i (fun i => z i) := by
  let b := UFrame.Branch.id U
  have sub : g ⊆ f := by
    obtain ⟨j,jd⟩ := h.nonempty
    exact (cov _ jd).trans (h.sub _ jd)
  have ne : g.Nonempty := by
    have hi : i ∈ g.slots := slot.symm ▸ Finset.mem_singleton_self _
    obtain ⟨_,a,-⟩ := Finset.mem_image.mp hi
    exact ⟨_,a⟩
  exact
    o.positive (b := b) (t := fun _ => t) (x := P.actors I) (v := P.views W)
      (r := fun _ => t.sched) (fun _ => o.ready)
      h ok (Eventually.of_forall fun _ => scale)
      (.stay docks h ok (Eventually.of_forall fun _ => fit) wide)
      (.refl ..) fit (climate fit)
      (Eventually.of_forall fun _ => ⟨Eventually.of_forall (fun _ => fit), _,fit,climate fit⟩)
      ne cov (forecast sub slot)

public theorem Pantry.delicious (o : Pantry P q) (docks : P.Docks)
    (scale : ∀ {y} (t : Terrain l y), (P.ask t).scale = q.regulator t.sched) :
    P.Delicious := by
  intro I U y t W d m wide ok f h fit g i cov slot
  obtain ⟨pos,live⟩ := o.serve docks (scale t) wide ok h fit cov slot
  refine ⟨_, pos, live, fun _ => ?_⟩
  simp only [Plate.volume, Schedule.paint, ClockData.bleed_tint]
  rfl

/-- Stationary rank formula, at a face with a single slot. -/
public theorem Pantry.calories (o : Pantry P q) (docks : P.Docks)
    (scale : (P.ask t).scale = q.regulator t.sched)
    {W : I → ℝ} (wide : ∀ᶠ j in U.f, 1 ≤ W j)
    (ok : (P.film.patch (fun _ => t)).OK d m)
    (h : d.Under f) (fit : Terrain.Fits f t)
    (cov : d.Covers g) {i} (slot : g.slots = {i}) :
    Calories (m.station U g) ((P.film.years W).lamp m)
      (fun z => S.clock.lenRR 0 (S.clock.bleed (t.sched.paint g (fun k => ↑(z k))))) := by
  obtain ⟨pos,live⟩ := o.serve docks scale wide ok h fit cov slot
  simp only [Schedule.paint, ClockData.bleed_tint]
  refine Calories.of_positive pos rfl zero_lt_one ?_ live ?_
  · exact tendsto_const_nhds.congr (fun j => (P.actor.a.scale (P.views W j)).symm)
  · exact fun _ _ => (one_mul _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
