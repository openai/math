module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Charged

/-!
# The lenses: laws

Specification of lens lengths, prefixes, specialization gain bound
(P8 §§72.4,72.7). See also `Focus` for lens masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky} {S : Static}

namespace Shot

/-- Conditions for use of a lens. Note we *don't* require the slots
disjoint or ordered: there is simply zero lens area when no match. -/
structure On (d : Shot) (X Y : Shape K) : Prop where
  valid : d.Valid K
  left : X.Short
  right : Y.Short

variable {d : Shot} {X Y : Shape K}

theorem On.flip (h : d.On X Y) : d.flip.On Y X :=
  ⟨h.valid, h.right, h.left⟩

theorem On.mask (h : d.On X Y) {X' Y' : Shape K} (m : X'.Mask X) (n : Y'.Mask Y) :
    d.On X' Y' :=
  ⟨h.valid, h.left.mask m, h.right.mask n⟩

/-- Multiple lens comparisons with a fixed slot, at distinct primes. -/
structure Star {ι : Type*} (D : ι → Shot) (X : Shape K) (Y : ι → Shape K) : Prop where
  on (i) : (D i).On X (Y i)
  inj : Function.Injective (fun i => (D i).p)

end Shot

namespace Surface

variable (F : Surface K S)

/-- Mixed intersection length after specialization. -/
def hit (d : Shot) {X Y : Shape K} {A} (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) : ℝ :=
  d.area X Y * rk ((F.left d X Y).cut x ⊓ (F.right d X Y).cut y)

structure LensLaw : Prop where
  lens_flip (d : Shot) (X Y) :
    F.lens d.flip X Y = (F.lens d Y X).flip
  lens_rank {d : Shot} {X Y} (h : d.On X Y) :
    (F.lens d X Y).screen.rank = 1 ↔ 0 < d.area X Y
  /-- Left marginal. -/
  area_left {d : Shot} {X Y : Shape K} (h : d.On X Y) {A} (x : (F.slot X).Cut A) :
    d.area X Y * rk ((F.left d X Y).cut x) = d.contact K (F.occ x) Y.thick
  mod_left {d : Shot} {X Y} (h : d.On X Y) : (F.left d X Y).Mod
  /-- Prefix compatibility. -/
  hit_into {d : Shot} {X Y X' : Shape K} (h : d.On X Y) (m : X'.Starts X)
      {A} (x : (F.slot X').Cut A) (y : (F.slot Y).Cut A) :
    F.hit d (F.into m x) y = F.hit d x y
  /-- Gains charge across primes. -/
  charges_left {ι : Type} [Fintype ι] (D : ι → Shot) (X : Shape K) (Y : ι → Shape K)
      (h : Shot.Star D X Y) (hX : X.Regular) :
    (F.fee X).Charges (fun i => F.left (D i) X (Y i)) (fun i => (D i).area X (Y i))

end Surface
end OAI.NumberTheory.Langlands.GaloisReciprocity
