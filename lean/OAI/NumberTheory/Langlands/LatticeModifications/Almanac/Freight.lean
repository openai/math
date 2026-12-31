module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Packet
import OAI.NumberTheory.Langlands.IsoA.MapFlag
import OAI.NumberTheory.Langlands.LatticeModifications.CatWords.SlotProduct
import OAI.NumberTheory.Langlands.LatticeModifications.TerrainPostmark

/-!
# Packet transport

Redirecting the `Kept` hypothesis on a word to its raw tensor equivalent
at a station. Uses `unload` and the product structure isomorphism of
the fiber functor; no remote hypothesis. Receipts themselves always
translate as product-then-multiply.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

variable [GenericKit.{0}]

namespace Shipment
variable (S) (o : Outpost B) (s : Shipment)

abbrev PairCuts :=
  Sb (gen o.C (o.bundle S s.x ⊗ₒ o.bundle S s.y))

def unzip (z : o.Cuts S s.w) : s.PairCuts S o :=
  (o.fiber.mul (B.wire S s.x) (B.wire S s.y)).sub.symm
    (s.unload S o.sys z)

variable {s}

lemma unzip_load (h : s.Sound) (z) :
    s.unzip S o (s.load S o.sys z) =
      (o.fiber.mul (B.wire S s.x) (B.wire S s.y)).sub.symm z := by
  rw [unzip, unload_load S o.sys h]

lemma unzip_actual (h : s.Sound) (x : o.Cuts S s.x) (y : o.Cuts S s.y) :
    s.unzip S o (s.actual S o x y) = Sb.tensor x y := by
  rw [actual, freight, unzip_load S o h]
  change (o.fiber.mul _ _).sub.symm (o.fiber.wireSys.ten.rect x y) = _
  rw [TFun.wireSys_rect]
  exact OrderIso.symm_apply_apply _ _

def unzipped (h : s.Sound) : o.Cuts S s.w ≃o s.PairCuts S o :=
  (s.order S o.sys h).symm.trans (o.fiber.mul _ _).sub.symm

lemma unzip_eq (h : s.Sound) (z) : s.unzip S o z = s.unzipped S o h z := by
  rw [unzip, unload_eq S o.sys h]; rfl

lemma rk_unzip (h : s.Sound) (z) : rk (s.unzip S o z) = rk z := by
  rw [unzip, ← (o.fiber.mul _ _).rk_sub, OrderIso.apply_symm_apply, rk_unload S o.sys h]

lemma gap_unzip (h : s.Sound) (y z) :
    gap (s.unzip S o y) (s.unzip S o z) = gap y z := by
  unfold gap
  rw [rk_unzip S o h, unzip_eq S o h, unzip_eq S o h, ← map_inf,
    ← unzip_eq, rk_unzip S o h]

lemma gap_tensor_unzip (h : s.Sound) (x : o.Cuts S s.x) (y : o.Cuts S s.y) (z) :
    gap (Sb.tensor x y) (s.unzip S o z) = gap (s.actual S o x y) z := by
  rw [← unzip_actual S o h, gap_unzip S o h]

end Shipment

variable [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
variable {t : Terrain l (fun _ => a)}

def Route.unzip (r : Route I) {w : I → Sigils} (z : ∀ i, o.Cuts S (w i)) (i) :=
  (r.shipment i).unzip S o (redirect o S _ (z i))

namespace Placard

open CategoryTheory.Langlands

variable (P : Placard o b T s) (r : Route I) (z : ∀ i, o.Cuts S (s i).w)

lemma gap_ticket (e : Partition b.x b.z r.X r.Y r.A)
    {i : I} (hi : r.shipment i = s i)
    (p : Portico S) (q : Fare) (c : b.Centers (venues T)) :
    gap ((P.printer r t).ticket p q c i) (r.unzip z i) =
      gap (P.receipt i p q (c i)) (z i) := by
  have rr := P.receipt_eq (t := t) r e hi p q c
  unfold Printer.receipt at rr
  erw [r.rect] at rr
  exact (Shipment.gap_tensor_unzip S o (r.sound e.cat i) _ _ _).trans (by
    rw [rr]; exact gap_changeWord _ (congrArg Shipment.w hi.symm) _ _)

variable [Serre.Available.{0}] {P r z} {U : UFrame I}

open Filter in
lemma Registered.kept_iff (h : P.Registered U r t) {p q δ ε} :
    P.Kept U z p q δ ε ↔
      (P.printer r t).Kept U (r.unzip z) p q δ ε := by
  rw [Placard.kept_iff]
  apply forall₂_congr
  intro c _
  apply eventually_congr
  filter_upwards [h.route] with i hi
  rw [gap_ticket P r z h.part hi, div_le_iff₀ ((T i).unit_pos ..)]
  have f : (T i).unit B.gears (s i).w =
      (stage o I).fee (r.land T t) r.X r.Y i := by
    rw [← hi]
    exact (r.cap_unit o T t r.A i).symm.trans
      (h.part.cat.reserve_unit _ _ _ _ _ h.part.apart)
  rw [f]

lemma Registered.packet [StarTensor o.C] [WindowTensor o.C]
    (h : P.Registered U r t) [U.CI] (g : PacketTheorem) :
    (P.printer r t).PacketLaw U := by
  exact @g _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => ‹StarTensor o.C›)
    (fun _ => ‹WindowTensor o.C›) (fun _ => o.scalar) _ _ _ _ _ _ h.issues

end Placard
end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
