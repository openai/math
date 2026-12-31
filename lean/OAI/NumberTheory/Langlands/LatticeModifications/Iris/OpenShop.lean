module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Park
import OAI.NumberTheory.Langlands.LatticeModifications.Oath

/-!
# Activate an Arcade on a unary Crown

Use that we are ordinary (same orders left/right). Thus the schedule's
actual pigment induces horizontal widths on the base shape. The Crown
crop's payments through epochs become earnings. Wells as sold agree
literally on physical strings with prices, by the Diadem fit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Wall AG

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

/-- Width induced on the base shape. -/
def shapeWidth (g : Rise l Unit) :
    (S.clock.Pigment → ℝ) →ₗ[ℝ] ((g.shape g.base).Panel → ℝ) :=
  (g.width _).toLinearMap.comp <| g.sumPair.comp <| g.split.comp g.one.toLinearMap

variable {n : Unbiased s} {D : Diadem (Low s n)} (k : Crown D)

/-- Sending from a Rig through province sites to the quake. -/
def ship (hs : (Low s n).Ordinary) (X : D.Rig) :
    VDivR X.farm.param →ₗ[ℝ] (s.q.Pair → ℝ) where
  toFun d := here s k.province (k.fee X (k.ordinary hs X) d)
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

private lemma touch (hs : (Low s n).Ordinary) (X : D.Rig)
    (z : s.q.Pair) :
    ∃ y : X.farm.param.Touch, ∀ d, ship k hs X d z = D.A.depth * y.eval d := by
  let g := Low s n
  let t : g.Tags := fun _ => s.q.tag
  let x : g.Sites t := fun _ => z
  have h := k.epoch.unique D.stamp.positive X (g.costume t x).pilot (g.stone t x)
  obtain ⟨_,w⟩ := h.exists
  refine ⟨w.touch D.stamp.positive, fun d => ?_⟩
  change k.fee X _ d (k.province.site (g.solo t) z) = _
  rw [k.province_site, k.fee_loc, Model.measure_spec (by exact D.stamp.positive) h w]
  rfl

private theorem paid_height (hs : (Low s n).Ordinary) (u : S.clock.Pigment → ℝ)
    (X : D.Rig) :
    let g := Low s n
    k.price X (k.ordinary hs X) (g.split (g.one u)) =
      X.farm.hrz (shapeWidth g u) := by
  intro g
  rw [Rise.Dye.price_def, (k.valid X _).zero hs, LinearMap.zero_apply, map_zero, add_zero]
  rfl

private lemma plaza_earns
    (a : Airspace s) (hs : (Low s n).Ordinary) (u : S.clock.Pigment → ℝ)
    (hu : S.clock.Bold p s.q.shape.order u)
    {X : D.Rig} {x : ℝ} {d}
    (hx : 0 < x) (hd : ∀ y : X.farm.param.Touch, 0 ≤ y.eval d)
    (hw : X.farm.hrz (x • shapeWidth (Low s n) u) - X.farm.cl d ∈ X.farm.special.gd.weak) :
    (plaza a k.province u).earns x (ship k hs X d)
      ((k.crop X).delta D.A.depth (X.farm.hrz (x • shapeWidth (Low s n) u)) 0 d) := by
  let g := Low s n
  let h := k.ordinary hs X
  have ht : k.price X h (g.split (g.one (x • u))) = X.farm.hrz (x • shapeWidth g u) :=
    (paid_height k hs _ X).trans (by rw [map_smul])
  refine ⟨k.fee X h d, ⟨?_, ?_, ?_⟩, rfl, (k.pay g.one X h _ d).trans ?_⟩
  · exact g.bright_split _ fun _ => hu.smul hx
  · obtain ⟨rows⟩ := (k.day X).rows
    exact (k.valid_fee ..).mpr (rows.effective fun _ => hd _)
  · exact (k.weak ..).mpr ⟨X,h,d,rfl,by rw [ht]; exact hw⟩
  · rw [ht]

private lemma plaza_volume (a : Airspace s) (u) :
    (plaza a k.province u).gross = a.hill.shape.volume (shapeWidth (Low s n) u) := by
  let g := Low s n
  have h := g.volume_split g.base (g.one u)
  rw [Fintype.prod_unique] at h
  exact (k.province_gross u).trans h.symm

theorem active
    (hf : D.Fits (fun _ => s.q.tag))
    (a : Airspace s) (hs : (Low s n).Ordinary) (u)
    (hu : S.clock.Bold p s.q.shape.order u)
    {m : D.A.Birch} {e} (h : m.Sells k.epoch (Hill.weight l) e) :
    (plaza a k.province u).Active m k.epoch (Hill.weight l)
      (shapeWidth (Low s n) u) (ship k hs) where
  labels := rfl
  vol := rfl
  scale := zero_le_one
  gross := by
    change _ = 1 * _
    rw [one_mul]
    exact plaza_volume k a u
  pull := fun {X Y} b d => congrArg (here s k.province)
    (k.fee_move b (k.ordinary hs X) (k.ordinary hs Y) d)
  range := fun {X d _} hd z => by
    obtain ⟨y, hy⟩ := touch k hs X z
    rw [hy]
    exact hd y
  earns := fun {_ _ _} hx hd hw => by
    have hp := plaza_earns k a hs u hu hx hd hw
    rw [show (plaza a k.province u).scale = 1 from rfl, one_mul]
    exact hp
  wells := fun {X d b} hb => by
    let g := Low s n
    let t : g.Tags := fun _ => s.q.tag
    funext z
    let x : g.Sites t := fun _ => z
    change k.fee X _ d (k.province.site (g.solo t) z) = _
    rw [k.province_site, k.fee_read hf, h.read hb (D.stamp.active g g.base _ t hf)]
    exact (h.valid hb).stoneHeight_diagram _ (Rise.label x)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
