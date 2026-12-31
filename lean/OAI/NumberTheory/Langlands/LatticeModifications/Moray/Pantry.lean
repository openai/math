module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin

/-!
# Static Lounge purchase

* One unary slot at a time, Terrain static.
* `Pantry` data: `Lounge` geometry plus allowed residual roots.
* `Cove` terrain qualification.
* `Gate`: geometry and slot licensed. Independent of plaque.
* Aperture leaves headroom for actual receipts. Use **strictly** below `rate`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Filigree Wall Supply KH Filter
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}

structure Cove (g : Rise l Unit) (K : Set S.clock.Color) (t : Terrain l y)
    (f : Face) (j : ℕ) : Prop where
  fits : Terrain.Fits f t
  slots : f.slots = {j}
  pins : Pinned g t j
  belt : Belt g K
  colors : ∀ i ∈ f, t.colors i ∈ K

namespace Cove

lemma ne (h : Cove g K t f j) : f.Nonempty := by
  have : f.slots.Nonempty := by rw [h.slots]; simp
  exact Finset.image_nonempty.mp this

lemma host (h : Cove g K t f j) {I : Type} (U : UFrame I) :
    Host g U (fun _ => t) f j K :=
  ⟨h.belt, h.slots, Eventually.of_forall fun _ => h.pins,
    Eventually.of_forall fun _ => h.colors⟩

lemma mono (h : Cove g K t f j) {f' : Face} (sub : f' ⊆ f) (ne : f'.Nonempty) :
    Cove g K t f' j := by
  refine ⟨h.fits.mono sub, ?_, h.pins, h.belt, fun c hc => h.colors _ (sub hc)⟩
  have ss : f'.slots ⊆ {j} := by rw [← h.slots]; exact Finset.image_subset_image sub
  obtain ⟨x,hx⟩ : f'.slots.Nonempty := Finset.image_nonempty.mpr ne
  obtain rfl := Finset.mem_singleton.mp (ss hx)
  exact Finset.Subset.antisymm ss (Finset.singleton_subset_iff.mpr hx)

lemma exists_cove (o : g.Ordinary) (slots : f.slots = {j})
    (pins : Pinned g t j) (fit : Terrain.Fits f t) :
    ∃ K, Cove g K t f j := by
  refine ⟨t.colors '' f, fit, slots, pins,
    ⟨((f.finite_toSet).image _).isCompact, ?_⟩, fun c hc => ⟨_,hc,rfl⟩⟩
  rintro _ ⟨c,hc,rfl⟩
  have shape : y j = g.y () := congrArg (fun r : l.Quake => r.shape) pins
  have hj : c.1 = j := by
    apply Finset.mem_singleton.mp
    rw [← slots]
    exact Finset.mem_image_of_mem _ hc
  have h := fit.legal.chamber c hc
  rw [hj,shape] at h
  generalize t.side c = b at h
  cases b with
  | false => exact h
  | true => rwa [o ()]

end Cove

structure Pantry (g : Rise l Unit) where
  L : Lounge g
  Y : Set (Root g)

namespace Pantry

variable (P : Pantry g)

abbrev Valid (r : Reservoir) := P.L.Stocked r P.Y

abbrev rate (D : Daylight S) (K : Set S.clock.Color) := P.L.rate D P.Y K

abbrev district (D : Daylight S) (v : S.FanMap) := P.L.zone D P.Y v v.mass

/-- Once the actual Crown and Seal are selected, coupon at depth n.
The rate of the District is not used here. -/
def site {a : Diadem g} (k : Crown a) (v : S.FanMap) (c : P.L.Seal)
    (n : ℕ+) : Site k.province where
  D := n.val * a.A.depth
  e := k.coupon P.L.weave c n (v.coin l)
  R x y := v.mass * P.L.weave.form.vol (g.cloth x,y)

def tariff (t : Terrain l y) (f : Face) (v : S.FanMap) (x : Col → ℚ) (b : ℚ) : ℝ :=
  v.mass * P.L.weave.form.vol (g.cloth (t.sched.paint f fun i => x i), b)

lemma rate_pos (D : Daylight S) (K) : 0 < P.rate D K := P.L.rate_pos ..

structure Gate (r : Reservoir) (K : Set S.clock.Color) (t : Terrain l y)
    (f : Face) (j : ℕ) : Prop extends Cove g K t f j where
  valid : P.Valid r

variable {P} {r : Reservoir}

lemma Gate.room (h : P.Gate r K t f j) (D : Daylight S) :
    Room g P.L.weave.aperture K (((8 * P.rate D K) : ℚ) : ℝ) :=
  ⟨h.valid.weave.pos, fun b _ m =>
    (P.L.rate_radius h.valid.ordinary h.valid.weave.pos D h.valid.finite h.belt).2 _ m b⟩

end Pantry
end OAI.NumberTheory.Langlands.LatticeModifications.Moray

