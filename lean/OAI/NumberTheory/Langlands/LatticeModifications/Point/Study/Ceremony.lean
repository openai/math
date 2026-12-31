module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Royal
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cistern
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

/-!
# Full and reserve books for the single-player test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Study

open Supply Terrain Camera

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type} {B : Backdrop}

section
variable {p : Nat.Primes} {l : S.Scope p} (s : Study l I) (D : Dress)

abbrev dome := s.U.Sky (s.sites D)
abbrev home := s.r.Home s.U D.hull
abbrev abroad := s.r.Abroad s.U D.hull
abbrev stock (i : I) := D.take.stock Badge.chip (s.m D i)
abbrev music (i : I) := D.splits.tracks s.r i (s.m D i)

abbrev actual (i : I) := D.take.stock s.r.x (s.m D i)
abbrev fabric (i : I) (c : D.take.Leaf (s.m D i) → Chip) :=
  { s.stock D i with chip := c }

variable {s D} (w : s.Wears D) (i : I)
include w

lemma Wears.chip : (s.actual D i).chip = (s.stock D i).chip :=
  funext fun a => w.price _ a.1.2

lemma Wears.stock : s.actual D i = s.stock D i :=
  congrArg (s.fabric D i) (w.chip i)

end

variable [GenericKit.{0}] [VelocityKit.{0}] (o : Beacon B I)
  {l : S.Scope o.p} (s : Study l I) (D : Dress)

-- Argument order s D o preferable? o inferable? p doesn't determine o.
abbrev Band := ∀ i, Optic (o.out i) S (s.stock D i)
abbrev day := s.r.capsule o.vox B.gears ⊤ D.hull
abbrev lease := s.r.lease D.hull s.blotter (s.day o D)
abbrev evening :=
  s.r.capsule o.vox B.gears D.reserve D.hull

abbrev Usual := (s.day o D).Paid s.U (s.r.Allows D.hull) (s.t.sched.harvest D.hull)

structure Party where
  w : s.Wears D
  hd : (s.day o D).Valid s.U
  he : (s.evening o D).Valid s.U
  v : Viewport s.U
  width (i) : v.width i = 1
  band : s.Band o D
  usual : s.Usual o D

namespace Party
variable {o s D} (P : s.Party o D)

section
-- Transport the solder from actual to billed stock. This transport is
-- definitionally trivial in a regular study.
abbrev actualBraid (i : I) :=
  (o.out i).rep.solder (D.splits.gate B.rates S.chassis s.r.x (P.w.uniform i))

variable (i : I) {c : D.take.Leaf (s.m D i) → Chip}

open scoped Ac

def sewn (e : (s.actual D i).chip = c) :
    IsoA ((o.out i).rep.wire ((s.fabric D i c).lab B.rates S.chassis) ⊗ₒ (s.evening o D).bundle i)
      ((s.day o D).bundle i) :=
  e ▸ P.actualBraid i

def turned (e : (s.actual D i).chip = c) (b : Optic (o.out i) S (s.fabric D i c)) :
    Optic (o.out i) S (s.actual D i) where
  stage := b.stage
  mask := (congrArg (fun d => (o.out i).rep.wire
    ((s.fabric D i d).lab B.rates S.chassis)) e.symm) ▸ b.mask

lemma cut' (e : (s.actual D i).chip = c) (x) :
    (s.day o D).cut i x =
      ((gen (o.C i)).map (P.sewn i e).hom).push
        (((s.fabric D i c).coupon (o.vox i) (s.music D i x)).tensor
          ((s.evening o D).cut i x)) := by
  cases e
  exact (D.splits.solder (R := B.rates) ⟨_,_,o.choir i,(o.out i).rep,o.vocal i⟩
    s.r i (P.w.uniform i) x).symm

lemma full' (e : (s.actual D i).chip = c) (b : Optic (o.out i) S (s.fabric D i c)) :
    (b.addOn (P.sewn i e)).mask =
      ((turned i e b).addOn (P.actualBraid i)).mask := by cases e; rfl

lemma image' (e : (s.actual D i).chip = c) (b : Optic (o.out i) S (s.fabric D i c))
    (H x) :
    Optic.image b H (s.music D i x) =
      Optic.image (turned i e b) H (s.music D i x) := by cases e; rfl

abbrev braid :
    IsoA ((o.out i).rep.wire ((s.stock D i).lab B.rates S.chassis) ⊗ₒ (s.evening o D).bundle i)
      ((s.day o D).bundle i) :=
  P.sewn i (P.w.chip i)

abbrev trueBand : Optic (o.out i) S (s.actual D i) :=
  turned i (P.w.chip i) (P.band i)

end

abbrev full (i : I) : Camera ((s.day o D).bundle i) :=
  (P.band i).addOn (P.braid i)

abbrev image (i : I) (H : ℝ) (x) := Optic.image (P.band i) H (s.music D i x)

lemma cut (i) (x) :
    (s.day o D).cut i x =
      ((gen (o.C i)).map (P.braid i).hom).push
        (((s.stock D i).coupon (o.vox i) (s.music D i x)).tensor ((s.evening o D).cut i x)) :=
  P.cut' i (P.w.chip i) x

lemma full_true (i) :
    (P.full i).mask =
      ((P.trueBand i).addOn (P.actualBraid i)).mask :=
  P.full' i (P.w.chip i) (P.band i)

lemma image_true (i H x) :
    P.image i H x =
      Optic.image (P.trueBand i) H (s.music D i x) :=
  image' i (P.w.chip i) (P.band i) H x

include P in
lemma mass (i) : (s.day o D).mass i = (s.stock D i).bill * (s.evening o D).mass i := by
  dsimp only [day,evening,Station.capsule]
  rw [← mul_assoc]
  exact congrArg (· * _) (D.splits.mass s.r.x (P.w.uniform _))

include P in
lemma unit (i) : (s.day o D).unit i = (s.stock D i).bill * (s.evening o D).unit i :=
  D.splits.unit _ _ _ (P.w.uniform _)

abbrev paper := (s.day o D).book P.hd P.v
abbrev surplus := (s.evening o D).book P.he P.v
abbrev masked := roll P.hd P.v P.full

variable [Serre.Available.{0}]
abbrev maskPic := ((s.day o D).sound P.v).printPic (feed P.v.W P.full)

abbrev face := P.paper.book.surface
abbrev backing := P.surplus.book.surface
abbrev dance := P.masked.book.surface

def Revenue (η) :=
  Freshet P.dance (s.abroad D) (s.t.sched.harvest D.hull - ((s.lease o D).r s.u + η))

end Party
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Study
