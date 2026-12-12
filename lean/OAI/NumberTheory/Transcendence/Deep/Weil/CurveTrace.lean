module

public import OAI.NumberTheory.Transcendence.Deep.Weil.DeRhamSpec
public import OAI.NumberTheory.Transcendence.Deep.Weil.Coordinate
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.LinearAlgebra.Trace
import OAI.NumberTheory.Transcendence.Deep.Weil.PointCount
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.FieldTheory.Finite.Basic

/-!
# Curve trace on the complex fiber

In the setting of de Rham extensions of DeRhamSpec, restrict to
curves (smooth projective and geometrically connected, relative dimension
one). Assembly node `CTraceCurve` for the usual identity on H¹.
Here also passing between two formulations of counts.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Weil

class CTraceCurve : Prop where
  trace_one {S : Setting} {τ : S.O →+* ℂ} (E : CExtension τ)
    {X : SchFT S.O} [Smooth X.π] [IsProjective X.π] [GeometricallyConnected X.π]
    (hd : Dim X 1)
    {n : ℕ} (hn : 0 < n)
    {f : SpecEnd X} (hf : Framed n f) :
    LinearMap.trace ℂ _ (E.sp f 1) = S.p ^ n + 1 - count f

/-! ### Curves descending to a ring with finite residue field -/

variable {S : Setting} {R : Type} [CommRing R]
  {X : SchFT S.O} {Y : SchFT R}
  {i : R →+* S.O} {n : ℕ} {f : SpecEnd X}

def OverFrob (c : SFT.Cart (Sp.map i) X Y) (n : ℕ) (f : SpecEnd X) : Prop :=
  f.hom ≫ (specCart X).hom ≫ c.hom = absF X n ≫ (specCart X).hom ≫ c.hom

variable {c : SFT.Cart (Sp.map i) X Y}

lemma OverFrob.framed [IsProjective Y.π] (h : OverFrob c n f) : Framed n f := by
  obtain ⟨ι, fin, a, ha⟩ := exists_embeds Y
  refine ⟨ι, fin, _, ha.cart c, ?_⟩
  simpa only [Coord, proj, Category.assoc] using congrArg (· ≫ a) h

lemma OverFrob.act (h : OverFrob c n f) (x : Pts X) :
    c.hom.pt (act f x).val = (c.hom.pt x.val).map (iterateFrobenius S.k S.p n) := by
  obtain ⟨x,rfl⟩ := (specPts X).surjective x
  rw [act_specPts]
  change c.hom.pt ((specCart X).hom.pt (f.hom.pt x.val)) =
    (c.hom.pt ((specCart X).hom.pt x.val)).map (iterateFrobenius S.k S.p n)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, h,
    Scheme.pt.pt_comp, absF, Scheme.iterateFrobenius_pt, Scheme.pt.pt_map]
  rfl

variable {K : Type} [Field K] [Finite K]

lemma frob_pt_fixed {Z : Scheme.{0}} (hn : 0 < n)
    (hK : Nat.card K = S.p ^ n) (e : K →+* S.k) (z : Z.pt S.k) :
    z.map (iterateFrobenius S.k S.p n) = z ↔ ∃ y : Z.pt K, y.map e = z := by
  have he (a : K) : iterateFrobenius S.k S.p n (e a) = e a := by
    let := Fintype.ofFinite K
    rw [iterateFrobenius_def, ← map_pow, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]
  refine ⟨fun hz => (Scheme.pt.exists_map_field_iff e z).mpr ?_, ?_⟩
  · have := finite_field S hn
    let j : K → fixedField S n := fun a => ⟨e a, he a⟩
    have hi : Function.Injective j := fun _ _ h => e.injective (congrArg Subtype.val h)
    have hj := hi.bijective_of_nat_card_le (by rw [hK, card_field S hn])
    rintro _ ⟨s,rfl⟩
    have hm : z.eval s ∈ fixedField S n := show iterateFrobenius _ _ _ _ = z.eval s by
      rw [← Scheme.pt.eval_map, hz]
    obtain ⟨a,ha⟩ := hj.2 ⟨z.eval s, hm⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  · rintro ⟨y,rfl⟩
    rw [Scheme.pt.map_map]
    exact congrArg y.map (RingHom.ext he)

lemma OverFrob.count_eq (h : OverFrob c n f) (hn : 0 < n)
    (hK : Nat.card K = S.p ^ n) (e : K →+* S.k) (t : R →+* K)
    (ht : e.comp t = S.σ.comp i) :
    count f = Nat.card (Y.pt (Sp.pt t)) := by
  let d := c.ptEquiv (Sp.pt S.σ)
  have hs : (Sp.pt t).map e = (Sp.map i).pt (Sp.pt S.σ) := by
    rw [Sp.pt_map, Sp.map_pt, Sp.toRingHom_pt, ht]
  let j (y : Y.pt (Sp.pt t)) : Pts X := d.symm ((y.map e).cast hs)
  have hj (y) : (d (j y)).val = y.val.map e :=
    congrArg Subtype.val (d.apply_symm_apply ((y.map e).cast hs))
  have fixed (x) : Weil.act f x = x ↔ ∃ z : Y.X.pt K, z.map e = (d x).val := by
    rw [← d.injective.eq_iff, ← Subtype.val_inj, ← frob_pt_fixed hn hK]
    exact (congrArg (· = (d x).val) (h.act x)).to_iff
  let g (y : Y.pt (Sp.pt t)) : Fixed f := ⟨j y, (fixed _).mpr ⟨y.val, (hj y).symm⟩⟩
  refine (Nat.card_eq_of_bijective (f := g) ⟨?_, ?_⟩).symm
  · intro a b hab
    refine Subtype.ext (Scheme.pt.map_field_injective e ?_)
    have eq : j a = j b := Subtype.ext_iff.mp hab
    exact (hj a).symm.trans ((congrArg (fun w => (d w).val) eq).trans (hj b))
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz⟩ := (fixed x).mp hx
    have hb : Y.π.pt z = Sp.pt t := by
      apply Scheme.pt.map_field_injective e
      dsimp only
      rw [← Scheme.pt.pt_map, hz, hs]
      exact (d x).property
    exact ⟨⟨z,hb⟩, Subtype.ext (d.injective (Subtype.ext ((hj ⟨z,hb⟩).trans hz)))⟩

end OAI.NumberTheory.Transcendence.Deep.Weil
