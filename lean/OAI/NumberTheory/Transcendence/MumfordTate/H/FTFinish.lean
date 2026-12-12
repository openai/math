module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.FTFinitude
public import OAI.NumberTheory.Transcendence.Geo.Limit.SnPairSpec
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.MumfordTate.H.FTModel
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified

/-!
# Assembling geometric finiteness

Spread over an open of Spec ℤ, choose a prime, and apply Model.finite.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.FT

open AlgebraicGeometry CategoryTheory Filter

variable {R : Type} [CommRing R] (P : SnPair (Sp R))

lemma avoids {X : Scheme.{0}} (D : X.IdealSheafData)
    {B : Type} [CommRing B] (x : X.pt B) :
    D.eval x = ⊤ ↔ ∀ t, x.hom t ∉ D.support := by
  rw [← Sp.ideal_injective.eq_iff, Sp.ideal_top, Scheme.IdealSheafData.ideal_eval,
    ← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap,
    ← le_bot_iff]
  rfl

def ofCart {X : SchFT ℚ} {u : Sp ℚ ⟶ Sp R} (c : SFT.Cart u X P.U)
    (thin : ∀ (B : Type) [CommRing B] (x y : (Sp R).pt B), x = y) : Model X.X R where
  pair := P
  j := c.hom ≫ P.j.hom
  thin := thin
  inj _ _ x y h :=
    c.pb.pt_ext (P.j.hom.pt_injective (by simpa [Scheme.pt.pt_comp] using h))
      (by
        rw [← Sp.pt_toRingHom (X.π.pt x), ← Sp.pt_toRingHom (X.π.pt y)]
        exact congrArg _ (Subsingleton.elim ..))
  crit {B} _ i x := by
    constructor
    · rintro ⟨y,rfl⟩ l
      refine (avoids ..).mpr (fun t => (P.range _).mp ?_ l)
      rw [Scheme.pt.hom_pt, ← Category.assoc, Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    · intro h
      have sub : Set.range x.hom ⊆ Set.range P.j.hom := by
        rintro _ ⟨t,rfl⟩
        exact (P.range _).mpr (fun l => (avoids ..).mp (h l) t)
      let y : P.U.X.pt B := ⟨IsOpenImmersion.lift _ _ sub⟩
      refine ⟨c.pb.ptLift y (Sp.pt i) (thin ..), ?_⟩
      rw [Scheme.pt.pt_comp, c.pb.ptLift_fst]
      exact Scheme.pt.ext (IsOpenImmersion.lift_fac ..)

open Spread

abbrev away (n : ℕ) := Localization.Away (n.factorial : ℤ)

lemma away_thin (n : ℕ) (B : Type) [CommRing B] (x y : (Sp (away n)).pt B) : x = y := by
  rw [← Sp.pt_toRingHom x, ← Sp.pt_toRingHom y]
  exact congrArg Sp.pt (IsLocalization.ringHom_ext (Submonoid.powers (n.factorial : ℤ))
    (Subsingleton.elim ..))

lemma exists_model [Resolution] [BasicFacts.{0}] [SnPairSpread]
    (X : Scheme.{0}) [IsAffine X] (π : X ⟶ Sp ℚ) [Smooth π] :
    ∃ n, Nonempty (Model X (away n)) := by
  have : IsSFT π := {}
  let U : SchFT ℚ := ⟨X, π⟩
  have : IsAffine U.X := inferInstanceAs (IsAffine X)
  have : Smooth U.π := inferInstanceAs (Smooth π)
  obtain ⟨Q,e,_⟩ := SnPair.compactify_affine U
  let S := (RingTower.factorial ℤ ℚ).spec
  obtain ⟨n,P,⟨c⟩⟩ := (SnPairSpread.descends S Q).exists
  refine ⟨n, ?_⟩
  change Nonempty (Model U.X _)
  rw [← e]
  exact ⟨ofCart P c (away_thin n)⟩

open Arith.Local

def cp (p ℓ : Nat.Primes) (nd : ¬ (p : ℕ) ∣ (ℓ : ℕ))
    (g : GQp p) (q : ℕ) (gt : 1 < q) (hg : IsGeoFrob g q) : Fro ℂ_[p] ℓ where
  σ := act g
  norm := norm_smul_cp g
  nl := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (p.prop.coprime_iff_not_dvd.mpr nd)
  q := q
  gt := gt
  mod := hg.cp
  torsion x n hx := by
    rw [← map_pow, ← hg.root_cp (fun h => nd (p.prop.dvd_of_dvd_pow h)) hx]
    exact smul_inv_smul g x

public lemma Finitude.assemblyStep [Resolution] [BasicFacts.{0}] [SnPairSpread] :
    Finitude := by
  constructor
  intro X _ π _ ℓ
  obtain ⟨n,⟨M⟩⟩ := exists_model X π
  have t : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [t.eventually (eventually_gt_atTop n.factorial),
    t.eventually (eventually_gt_atTop ℓ.val)] with p high gt
  intro g q qgt hg α m hm
  have nd : ¬ (p : ℕ) ∣ (ℓ : ℕ) :=
    fun d => gt.not_ge (Nat.le_of_dvd ℓ.prop.pos d)
  have unit : IsUnit (Int.castRingHom (integers ℂ_[p]) (n.factorial : ℤ)) := by
    rw [map_natCast]
    exact (isUnit_natCast p ℂ_[p] _).mpr (fun d => high.not_ge (Nat.le_of_dvd n.factorial_pos d))
  exact M.finite (cp p ℓ nd g q qgt hg) (Localization.awayLift _ _ unit) hm

end OAI.NumberTheory.Transcendence.MumfordTate.H.FT
