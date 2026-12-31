module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Credentials
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Freight
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Grant
import OAI.NumberTheory.Langlands.LatticeModifications.CatWords.SlotProduct
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.GenericCylinder

/-!
# Actual shipment cost, and monotonicity in fares
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac
open Anchor Filter _root_.Topology
open scoped Ac
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

namespace Shipment

variable [GenericKit.{0}] (S) (o : Outpost B) {s : Shipment}

lemma rk_actual (h : s.Sound) (x y) :
    rk (s.actual S o x y) = rk x * rk y := by
  rw [← rk_unzip S o h, unzip_actual S o h]
  exact Sb.rk_tensor ..

lemma gap_actual (h : s.Sound) (x x' y y') :
    gap (s.actual S o x y) (s.actual S o x' y') ≤
      gap x x' * rk y + rk x * gap y y' := by
  let z := s.actual S o (x ⊓ x') (y ⊓ y')
  have hz : z ≤ s.actual S o x y := s.freight_mono S o.sys inf_le_left inf_le_left
  have hz' : z ≤ s.actual S o x' y' := s.freight_mono S o.sys inf_le_right inf_le_right
  refine (gap_anti_right hz' _).trans ?_
  rw [gap_eq, sup_eq_left.mpr hz]
  unfold z
  rw [rk_actual S o h, rk_actual S o h, gap,gap]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (rk_mono (inf_le_left (a := x) (b := x'))))
    (sub_nonneg.mpr (rk_mono (inf_le_left (a := y) (b := y'))))]

end Shipment
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
variable {t : Terrain l (fun _ => a)}

namespace Placard.Registered
variable {P : Placard o b T s} {r : Route I} {U : UFrame I} (h : P.Registered U r t)

include h

lemma ci : U.CI := by
  have hx : b.x ∈ r.A.slots := by rw [h.part.slots]; simp
  obtain ⟨_,hd,_⟩ := Finset.mem_image.mp hx
  exact (h.valid.flight.big _ hd).ci

lemma fees {i} (e : r.shipment i = s i) :
    (actualTariff o T s U).fee i =
      (r.cap o T t r.X).unit i * (r.cap o T t r.Y).unit i := by
  change (T i).unit _ _ = _
  rw [← e]
  exact (r.cap_unit o T t r.A i).symm.trans
    (h.part.cat.reserve_unit _ _ _ _ _ h.part.apart)

variable {z z' : ∀ i, o.Cuts S (s i).w}
  {x x' : ∀ i, o.Cuts S (r.shipment i).x}
  {y y' : ∀ i, o.Cuts S (r.shipment i).y}
  {rx ry : ℝ}

lemma pair_gap
    (xz : Tendsto (fun i => gap (x i) (x' i) / (r.cap o T t r.X).unit i) U.f (𝓝 0))
    (yz : Tendsto (fun i => gap (y i) (y' i) / (r.cap o T t r.Y).unit i) U.f (𝓝 0))
    (xr : Tendsto (fun i => rk (x i) / (r.cap o T t r.X).unit i) U.f (𝓝 rx))
    (yr : Tendsto (fun i => rk (y i) / (r.cap o T t r.Y).unit i) U.f (𝓝 ry))
    (hz : ∀ᶠ i in U.f, redirect o S _ (z i) = (r.shipment i).actual S o (x i) (y i))
    (hz' : ∀ᶠ i in U.f, redirect o S _ (z' i) = (r.shipment i).actual S o (x' i) (y' i)) :
    Tendsto (fun i => gap (z i) (z' i) / (actualTariff o T s U).fee i) U.f (𝓝 0) := by
  have lim := (xz.mul yr).add (xr.mul yz)
  rw [mul_zero, zero_mul, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun i => div_nonneg (gap_nonneg ..) ((T i).unit_pos ..).le) ?_
  filter_upwards [h.route,hz,hz'] with i e p p'
  have cost := Shipment.gap_actual S o (r.sound h.part.cat i) (x i) (x' i) (y i) (y' i)
  rw [← p, ← p', redirect, redirect, gap_changeWord _ (congrArg Shipment.w e.symm)] at cost
  rw [div_mul_div_comm,div_mul_div_comm, ← add_div, ← h.fees e]
  exact div_le_div_of_nonneg_right cost ((T i).unit_pos ..).le

variable {d : b.Plaint (venues T)}

/-- Slot prints associated to the sale. -/
abbrev px (P : Placard o b T s) (r : Route I) (d : b.Plaint (venues T)) :=
  P.printX r (b.left d.port d.c) d.q.1

abbrev py (P : Placard o b T s) (r : Route I) (d : b.Plaint (venues T)) :=
  P.printZ r (b.right d.port d.c) d.q.2

lemma sale_eq (d : b.Plaint (venues T)) :
    ∀ᶠ i in U.f, redirect o S _ (P.sale d i) =
      (r.shipment i).actual S o (px P r d i) (py P r d i) := by
  filter_upwards [h.route] with i hi
  exact (redirect_actual o hi.symm _ _).symm

lemma sx (hd : d.Valid U) :
    (r.lease o T t r.X (b.left d.port d.c)).Issues U b.j (P.printX r (b.left d.port d.c)) :=
  h.issues.x hd.reads hd.nears

lemma sy (hd : d.Valid U) :
    (r.lease o T t r.Y (b.right d.port d.c)).Issues U b.j (P.printZ r (b.right d.port d.c)) :=
  h.issues.z hd.reads hd.nears

lemma sale_mono {d d' : b.Plaint (venues T)}
    (hd : d.Valid U) (hd' : d'.Valid U)
    (port : d.port = d'.port) (center : d.c = d'.c) (fare : d.q ≤ d'.q) :
    Tendsto (fun i => gap (P.sale d i) (P.sale d' i) / (actualTariff o T s U).fee i)
      U.f (𝓝 0) := by
  have := h.ci
  have x := h.sx hd
  have y := h.sy hd
  have a := x.jet hd.fits.left
  have b₀ := y.jet hd.fits.right
  refine h.pair_gap ?_ ?_ a.rank b₀.rank (h.sale_eq d) (h.sale_eq d')
  · unfold px
    rw [← port, ← center]
    exact x.settled.gap_limit hd.fits.left fare.1 a (x.jet hd'.fits.left)
  · unfold py
    rw [← port, ← center]
    exact y.settled.gap_limit hd.fits.right fare.2 b₀ (y.jet hd'.fits.right)

end Placard.Registered

variable {U : UFrame I}
section
variable {J : Type} {L : UFrame J} {e : J → UFrame I}

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Averages.tendsto {X : Type*} {F : I → X} {l₀ : Filter X} (a : Averages L e U)
    (h : ∀ᶠ j in L.f, Tendsto F (e j).f l₀) :
    Tendsto F U.f l₀ := fun _ hs => a.mpr (h.mono fun _ he => he hs)

omit [VelocityKit] [Serre.Available] in
lemma Averages.valid (a : Averages L e U) {d : b.Plaint (venues T)} (hd : d.Valid U) :
    ∀ᶠ j in L.f, d.Valid (e j) := by
  obtain ⟨δ,hδ,h⟩ := hd.nears
  filter_upwards [a.mp h] with j hj
  exact ⟨hd.reads,hd.fits,δ,hδ,hj⟩
end

namespace Placard.Credentials

variable {n : Cradle l a} {P : Placard o b T s} {μ : ℝ} (h : P.Credentials U n μ)

include h

lemma across : Across U (fun V => ∃ r t, P.Registered V r t) := by
  obtain ⟨_,_,_,_,_,_,_,all⟩ := h.stock
  exact (all _ zero_lt_one).mono fun _ ⟨_,_,k⟩ => ⟨_,_,k.toRegistered⟩

lemma sale_mono {d d' : b.Plaint (venues T)}
    (hd : d.Valid U) (hd' : d'.Valid U)
    (port : d.port = d'.port) (center : d.c = d'.c) (fare : d.q ≤ d'.q) :
    Tendsto (fun i => gap (P.sale d i) (P.sale d' i) / (actualTariff o T s U).fee i)
      U.f (𝓝 0) := by
  obtain ⟨_,_,_,avg,w⟩ := h.across
  apply avg.tendsto
  filter_upwards [w,avg.valid hd,avg.valid hd'] with j hj h₁ h₂
  obtain ⟨_,_,k⟩ := hj
  exact k.sale_mono h₁ h₂ port center fare

end Placard.Credentials
end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
