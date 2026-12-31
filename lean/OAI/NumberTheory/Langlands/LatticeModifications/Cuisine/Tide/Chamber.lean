module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Brunch

/-!
# Sunlit chamber eligibility

Convenience constructors for Tide readiness at bare stations. In
particular at Actual, use both `Lights` and `Sunlit` (from the hearth and
its day); we need the latter in order to ensure positive volumes
(`Fluid`). Uses the staging technology; not a general positivity
claim on arbitrary campaigns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open Stereo Costume Supply Emission Lander Filter
open scoped Ac

variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {d : Deck U} {t : Twin} {f : Face} {s : ℕ → ℕ}
variable [StageKit]

section
variable {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {m : T.Records}

lemma Primed.of_age (hE : E.On) (hx : ∀ i, (x i).Ready)
    (ha : (x.years v).Age U (x.buttons v) s d f m)
    (fluid : Fluid (x.years v) U m f) :
    Primed U (x.buttons v) s f m where
  age := ⟨_, ha⟩
  fluid := fluid
  wide := Eventually.of_forall fun i => (StageKit.staged hE (hx i) (v i)).wide
  onTokens := ha.sound.mono fun i hi => (StageKit.staged hE (hx i) (v i)).on hi

lemma Ready.of_age (hE : E.On) (hx : ∀ i, (x i).Ready)
    (good : t.Good)
    (left : (x.years v).Age U (x.buttons v) s d t.fx m)
    (right : (x.years v).Age U (x.buttons v) s d t.fy m)
    (both : (x.years v).Age U (x.buttons v) s d t.face m)
    (lx : Fluid (x.years v) U m t.fx)
    (ly : Fluid (x.years v) U m t.fy)
    (l : Fluid (x.years v) U m t.face) :
    Ready U (x.buttons v) s t m where
  good := good
  age := ⟨_, left, right, both⟩
  left := lx
  right := ly
  fluid := l
  wide := (Primed.of_age hE hx both l).wide
  onTokens := (Primed.of_age hE hx both l).onTokens
  split := both.sound.mono fun i hi => (StageKit.staged hE (hx i) (v i)).slotSplit hi

variable {q : Fuel} {A : T.Patch} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {r : I → Schedule c} [Vacuum.VacuumKit]

omit [StageKit] in
lemma Fluid.of_sunlit (sun : Sunlit q x v d A r)
    (ok : A.OK d m) (ne : f.Nonempty) (cov : d.Covers f) :
    Fluid (x.years v) U m f := by
  obtain ⟨w, hw, pos⟩ := sun ok ne cov
  exact ⟨_, hw.toThermal.positive ne, pos⟩

lemma Primed.of_sunlit (hE : E.On) (hx : ∀ i, (x i).Ready)
    (lights : Lights q x v d A) (sun : Sunlit q x v d A r)
    (ok : A.OK d m) (ne : f.Nonempty) (cov : d.Covers f) :
    Primed U (x.buttons v) (fun _ => q.d) f m :=
  .of_age hE hx (lights ok ne cov) (.of_sunlit sun ok ne cov)

lemma Ready.of_sunlit (hE : E.On) (hx : ∀ i, (x i).Ready)
    (lights : Lights q x v d A) (sun : Sunlit q x v d A r)
    (ok : A.OK d m) (good : t.Good) (cov : d.Covers t.face) :
    Ready U (x.buttons v) (fun _ => q.d) t m := by
  have cx : d.Covers t.fx := fun a ha => Finset.subset_union_left.trans (cov a ha)
  have cy : d.Covers t.fy := fun a ha => Finset.subset_union_right.trans (cov a ha)
  have left : t.fx.Nonempty := Finset.image_nonempty.mp (show t.fx.slots.Nonempty by
    rw [good.left]
    exact Finset.singleton_nonempty _)
  have right : t.fy.Nonempty := Finset.image_nonempty.mp (show t.fy.slots.Nonempty by
    rw [good.right]
    exact Finset.singleton_nonempty _)
  have ne : t.face.Nonempty := left.mono Finset.subset_union_left
  exact .of_age hE hx good (lights ok left cx) (lights ok right cy) (lights ok ne cov)
    (.of_sunlit sun ok left cx) (.of_sunlit sun ok right cy) (.of_sunlit sun ok ne cov)

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {H : Script} {P : Plate l E H} {q : Fuel}
  {m : (H.theme I).Records}
  {G : Face} {t' : I → Terrain l y} {W : I → ℝ}
variable [Vacuum.VacuumKit] [CableKit]

lemma Primed.of_cafe (w : P.Warm q) (c : P.Cafe q)
    (season : Terrain.Season U G t') (wide : ∀ᶠ i in U.f, 1 ≤ W i)
    (under : d.Under G) (inside : Terrain.Season.In G t' d.epoch)
    (ok : (P.film.patch t').OK d m) (h : f.Nonempty) (cov : d.Covers f) :
    Primed U (P.buttons W) (fun _ => q.d) f m :=
  .of_sunlit w.costumer (fun _ => w.ready) ((w.hearth season wide).lights under inside)
    ((c.day w season wide).lights under inside) ok h cov

lemma Ready.of_cafe (w : P.Warm q) (c : P.Cafe q)
    (season : Terrain.Season U G t') (wide : ∀ᶠ i in U.f, 1 ≤ W i)
    (under : d.Under G) (inside : Terrain.Season.In G t' d.epoch)
    (ok : (P.film.patch t').OK d m) (h : t.Good) (cov : d.Covers t.face) :
    Ready U (P.buttons W) (fun _ => q.d) t m :=
  .of_sunlit w.costumer (fun _ => w.ready) ((w.hearth season wide).lights under inside)
    ((c.day w season wide).lights under inside) ok h cov

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
