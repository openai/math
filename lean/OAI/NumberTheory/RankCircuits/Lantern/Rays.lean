module
public import OAI.NumberTheory.RankCircuits.Lantern.Seed
public import OAI.NumberTheory.EllipticRank.Oscillator.Terse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous
open NSA Growth ScaleSeq
open scoped Rack

variable {E : EC.Env}

/- From Lantern.Codon. -/
open Classical in
/-- Markers and bits except selected hidden bits. Includes even unlit bits. -/
@[internal] def partialCodon (E : EC.Env) (hide : IPred Bit) :
    Packet E ⟶ᵢ (Marks E ×ᵢ Bits E) :=
  ★(fun p => (p.1, fun j => if hide j then 0 else p.2.1 j))

theorem partialCodon_iff (hide : IPred Bit) (p q : Packet E) :
    partialCodon E hide p = partialCodon E hide q ↔
    marks p = marks q ∧ ∀ j, j ∉ hide → bits p j = bits q j := by
  standardize; simp only [Prod.mk.injEq]
  apply and_congr Iff.rfl
  rw [funext_iff]
  apply forall_congr'; intro j
  by_cases h : hide j <;> simp [h]

end Igneous

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt Leaf
open scoped Rack

variable (z : Archive) [z.Printer]

/-- Recodings with a name in the flexible budget.
Degree of flexibility: the names capture a whole catalogue
containing all terse permutations. -/
structure Songbook where
  catalog : IPred (HPerm (Packet z.E))
  size : info (ISub catalog) ≤ Q 40000
  capture : ∀ p, Terse p → p ∈ catalog
  budget : Budget
  includes : terseBudget ≤ budget
  scale : budget.q = QS 100000
  brief : Brief budget catalog
  ray {B C : Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C} {p}
    (s : Sends p X Y) (bp : Brief budget p) (x : ThinArrow X) (y : ThinArrow Y) :
    z.Hum (fun ω => z.penRay Y (hitEar p ω)) (z.penRay X)
  back {B C : Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C} {p}
    (s : Sends p X Y) (bp : Brief budget p) (x : ThinArrow X) (y : ThinArrow Y) :
    z.Hum (fun ω => z.penBack Y (hitEar p ω)) (z.penBack X)
  mt (b) {p : HPerm (Packet z.E)}
    (s : ∀ w, codon z.E (p w) = codon z.E w) (bp : Brief budget p) :
    z.Hum (fun ω => z.penMT b (hitEar p ω)) (z.penMT b)
  shadow (h b) {p : HPerm (Packet z.E)}
    (s : ∀ w, partialCodon z.E h (p w) = partialCodon z.E h w) (bp : Brief budget p) :
    z.Hum (fun ω => z.penShadow h b (hitEar p ω)) (z.penShadow h b)

class PrinterOK : Prop where
  book : Nonempty z.Songbook

  ray_nested {B C : Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C}
    (h : hFactors X Y) (x : ThinArrow X) (y : ThinArrow Y) :
    ((z.ray X).pair (z.ray Y)).val =ₐ[pressS.v] Igneous.W * hH X
  ray_joint {B C : Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C}
    (h : hIndep X Y) (x : ThinArrow X) (y : ThinArrow Y) :
    (z.ray (Leaf.joint X Y)).Near pressS (z.ray X + z.ray Y)
  ray_opposite {B C : Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C}
    (h : hIndep X Y) (j : hSeparate X Y) (x : ThinArrow X) (y : ThinArrow Y) :
    (z.ray X + z.back Y).Near pressS 0
  ray_nil : z.ray (nilRead (Packet z.E)) = 0
  ray_ray_nonneg {B C : Obj.{0}} (X : Packet z.E ⟶ᵢ B) (Y : Packet z.E ⟶ᵢ C)
    (x : ThinArrow X) (y : ThinArrow Y) :
    0 ≤ₐ[pressS.v] ((z.ray X).pair (z.ray Y)).val
  seed_eq : z.seed = z.mt + z.ray (letterbook z.E)
  mt_ray_nonneg {B : Obj.{0}} (X : Packet z.E ⟶ᵢ B) (x : ThinArrow X) :
    0 ≤ₐ[pressS.v] (z.mt.pair (z.ray X)).val
  seed_back_nonneg {B : Obj.{0}} {X : Packet z.E ⟶ᵢ B}
    (h : hFactors (codon z.E) X) (f : hFactors (letterbook z.E) X) (x : ThinArrow X) :
    0 ≤ₐ[pressS.v] (z.seed.pair (z.back X)).val
  shadowMT_ray {B : Obj.{0}} {X : Packet z.E ⟶ᵢ B} {hide : IPred Bit}
    (h : hIndep (partialCodon z.E hide) X) (x : ThinArrow X) :
    ((z.shadowMT hide).pair (z.ray X)).val =ₐ[pressS.v] 0
  seed_distance : (z.seed.d z.mt).val ≺ Q 451
  shadow_distance (hide : IPred Bit) (s : BitSlot)
    (h : ∀ j, j ∈ hide → bitSlot j = s) :
    (z.mt.d (z.shadowMT hide)).val ^ 2 =ₐ[pressS.v]
      temp (tau s)^2 * (hcard (ISub hide) * primeLog z.E)

export PrinterOK (ray_nested ray_joint ray_opposite ray_nil ray_ray_nonneg seed_eq mt_ray_nonneg
  seed_back_nonneg shadowMT_ray seed_distance shadow_distance)

variable [z.PrinterOK]

def songbook : z.Songbook := Classical.choice PrinterOK.book

theorem ray_sq {B : Obj.{0}} (X : Packet z.E ⟶ᵢ B) (x : ThinArrow X) :
    (z.ray X).norm.val ^ 2 =ₐ[pressS.v] Igneous.W * hH X := by
  have h := z.ray_nested (hFactors.refl X) x x
  rw [pair_self] at h
  rtrop

end Archive
end OAI.NumberTheory.RankCircuits
