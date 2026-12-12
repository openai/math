module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Op
public import OAI.NumberTheory.Transcendence.Geo.Along.Naive
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
public import OAI.NumberTheory.Transcendence.Shared.ModPower
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Finite.Basic

/-!
# Integral Frobenius operators

* `AbsPhi` bundles a Frobenius-semilinear endomorphism on the de Rham
  cohomology of a diagram of schemes which reduces to the operations
  of `Op` in all finite thickness.
* These operators exist uniquely under a completeness hypothesis on
  cohomology. We also introduce the hypothesis and inverse limit API.

Terminology: "absolute" here refers to the operation arising from an
*absolute* Frobenius at the special fiber, as opposed to a relative
one (`Model.relFrob`). The de Rham cohomology is still relative to the
base. No p-torsion-freeness of cohomology required.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Crys

open LogFam LogSch

variable {p : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

@[ext] structure Power (p : ℕ) (R : Type) [CommRing R] where
  φ : R →+* R
  modp (x : R) : (p:R) ∣ φ x - x ^ p

namespace Power

def zp (p : ℕ) [Fact p.Prime] : Power p ℤ_[p] where
  φ := .id _
  modp x := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_pow, RingHom.id_apply, ZMod.pow_card, sub_self]

variable (r : Power p R)

def pad (n : ℕ) : Pad p (ModPower p R n) where
  nil := ModPower.isNilpotent ..
  φ := ModPower.map p n r.φ
  modp x := by
    obtain ⟨x, rfl⟩ := ModPower.mk_surjective p n x
    simpa only [map_natCast, map_sub, map_pow, ModPower.map_mk]
      using map_dvd (ModPower.mk p n) (r.modp x)

@[simp] lemma pad_mk (n : ℕ) (x : R) :
    (r.pad n).φ (ModPower.mk p n x) = ModPower.mk p n (r.φ x) := rfl

lemma pad_down {m n} (e : m ≤ n) :
    (ModPower.down p e).comp (r.pad n).φ =
      (r.pad m).φ.comp (ModPower.down p e) :=
  ModPower.hom_ext (by simp)

lemma pad_factor (s : Pad p S) (σ : R →+* S) (h : σ.comp r.φ = s.φ.comp σ)
    {n : ℕ} (hn : (p:S) ^ n = 0) :
    (ModPower.factor p σ hn).comp (r.pad n).φ =
      s.φ.comp (ModPower.factor p σ hn) :=
  ModPower.hom_ext fun x => DFunLike.congr_fun h x

end Power

lemma scalars_eq : scalars R = spScalars R := rfl

variable {J : Type} [SmallCategory J]
    {D : J ⥤ SchFT R} {E : J ⥤ SchFT S} {A : Cell J} {i : ℤ}

abbrev Fam (D : J ⥤ SchFT R) := D ⋙ ofSFT (Sp R)

/-- Hypothesis on diagrams for relative adic completeness,
local purity, etc. -/
structure Good (D : J ⥤ SchFT R) : Prop where
  smooth (j : J) : Smooth (D.obj j).π
  projective (j : J) : IsProjective (D.obj j).π

lemma Good.coord (h : Good D) : HasCoord (Fam D) := HasCoord.ofSFT h.smooth

lemma Good.bc (h : Good D) {u} (c : SFT.CartNat u E D) : Good E where
  smooth j := MorphismProperty.of_isPullback (c.app j).pb (h.smooth j)
  projective j := IsProjective.of_isPullback (c.app j).pb (h.projective j)

abbrev H (D : J ⥤ SchFT R) (A : Cell J) (i : ℤ) := hcell (Fam D) A i

lemma hcell_smul {σ : R →+* S} (f : DMap (Fam E) (Fam D) (unitsMap (Sp.map σ)))
    (a : R) (x : H D A i) :
    f.hcell A i (a • x) = σ a • f.hcell A i x :=
  f.hcell_smul σ (map_scalars σ) A i a x

/-- Pullback by cartesian map. -/
def pullH {σ : R →+* S} (c : SFT.CartNat (Sp.map σ) E D) (A : Cell J) (i : ℤ) :
    H D A i →ₛₗ[σ] H E A i :=
  ⟨(c.units.hcell A i).toAddHom, hcell_smul c.units⟩

lemma mapN_pull {σ : R →+* S} (c : SFT.CartNat (Sp.map σ) E D)
    (x : (A.map D).HN i) :
    A.mapN E i ((A.cartAlong c).pullN i x) = pullH c A i (A.mapN D i x) :=
  A.mapN_pull c x

lemma hfrob_smul [Fact p.Prime] (o : Op) (r : Pad p R) (h : HasCoord (Fam D))
    (a : R) (x : H D A i) :
    o.frob r h A i (a • x) = r.φ a • o.frob r h A i x :=
  o.frob_smul ..

/-- Integral Frobenius-semilinear operator reducing to the given
operations in every finite thickness. -/
structure AbsPhi [Fact p.Prime] (o : Op) (r : Power p R)
    (D : J ⥤ SchFT R) (A : Cell J) (i : ℤ) where
  φ : H D A i →ₛₗ[r.φ] H D A i
  reduce {S : Type} [CommRing S] (s : Pad p S) {σ : R →+* S} (e : σ.comp r.φ = s.φ.comp σ)
    {G : J ⥤ LogFam (units (Sp S))} (f : DMap G (Fam D) (unitsMap (Sp.map σ)))
    (h : HasCoord G) (x) :
    f.hcell A i (φ x) = o.frob s h A i (f.hcell A i x)

namespace AbsPhi

variable [Fact p.Prime] {o : Op} {r : Power p R}
variable (ψ : AbsPhi o r D A i)

@[ext] lemma ext {ψ ψ' : AbsPhi o r D A i} (h : ψ.φ = ψ'.φ) : ψ = ψ' := by
  cases ψ; cases ψ'; cases h; rfl

lemma reduce_zp {D : J ⥤ SchFT ℤ_[p]} (ψ : AbsPhi o (Power.zp p) D A i)
    (s : Pad p S) {σ : ℤ_[p] →+* S} {G : J ⥤ LogFam (units (Sp S))}
    (f : DMap G (Fam D) (unitsMap (Sp.map σ))) (h : HasCoord G) (x) :
    f.hcell A i (ψ.φ x) = o.frob s h A i (f.hcell A i x) :=
  ψ.reduce s (PadicInt.ext_recNil s.nil ..) f h x

/-- Same operator on the naïve de Rham variant. -/
def φN : (A.map D).HN i →ₛₗ[r.φ] (A.map D).HN i :=
  (A.mapN D i).symm.toLinearMap.comp (ψ.φ.comp (A.mapN D i).toLinearMap)

lemma mapN_φN (x : (A.map D).HN i) :
    A.mapN D i (ψ.φN x) = ψ.φ (A.mapN D i x) := (A.mapN D i).apply_symm_apply _

lemma φN_symm (x : H D A i) :
    ψ.φN ((A.mapN D i).symm x) = (A.mapN D i).symm (ψ.φ x) := by
  apply (A.mapN D i).injective
  rw [mapN_φN, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end AbsPhi

/-- Choice of base changes to every modulus p ^ (n + 1). -/
structure Tower (p : ℕ) (D : J ⥤ SchFT R) where
  diag (n : ℕ) : J ⥤ SchFT (ModPower p R (n + 1))
  cart (n : ℕ) : SFT.CartNat (Sp.map (ModPower.mk p (n + 1))) (diag n) D

namespace Tower

instance : Inhabited (Tower p D) where
  default := ⟨_, fun _ => SFT.cartNat ..⟩

variable (d : Tower p D)

abbrev map (n : ℕ) := (d.cart n).units
lemma bc (n : ℕ) : (d.map n).IsBC := (d.cart n).isBC_units

lemma coord (h : HasCoord (Fam D)) (n : ℕ) : HasCoord (Fam (d.diag n)) :=
  h.bc (d.bc n)

abbrev cut (A : Cell J) (i : ℤ) (n : ℕ) :
    H D A i →ₛₗ[ModPower.mk p (R := R) (n + 1)] H (d.diag n) A i :=
  pullH (d.cart n) A i

lemma cut_apply (x : H D A i) (n : ℕ) :
    d.cut A i n x = (d.map n).hcell A i x := rfl

variable {G : J ⥤ LogFam (units (Sp S))} {σ : R →+* S}
    (f : DMap G (Fam D) (unitsMap (Sp.map σ)))
    {n : ℕ} (τ : ModPower p R (n + 1) →+* S) (e : τ.comp (ModPower.mk p (n + 1)) = σ)

def lift : DMap G (Fam (d.diag n)) (unitsMap (Sp.map τ)) :=
  (d.bc n).lift f _ (by rw [← unitsMap_comp, ← Sp.map_comp, e])

@[reassoc] lemma lift_hom (j : J) :
    ((d.lift f τ e).app j).hom ≫ ((d.map n).app j).hom = (f.app j).hom :=
  (d.bc n).lift_hom ..

lemma lift_hcell (x : H D A i) :
    (d.lift f τ e).hcell A i (d.cut A i n x) = f.hcell A i x := by
  rw [cut_apply, ← AddMonoidHom.comp_apply, ← DMap.hcell_comp,
    DMap.hcell_congr _ f (d.lift_hom f τ e)]

abbrev down {m : ℕ} (h : m ≤ n) :=
  d.lift (d.map m) (ModPower.down p (Nat.succ_le_succ h)) (ModPower.down_comp_mk ..)

@[reassoc] lemma down_hom {m : ℕ} (h : m ≤ n) (j : J) :
    ((d.down h).app j).hom ≫ ((d.map n).app j).hom = ((d.map m).app j).hom :=
  d.lift_hom ..

lemma down_hcell {m : ℕ} (h : m ≤ n) (x : H D A i) :
    (d.down h).hcell A i (d.cut A i n x) = d.cut A i m x :=
  d.lift_hcell ..

def Compatible (y : ∀ n, H (d.diag n) A i) : Prop :=
  ∀ ⦃m n : ℕ⦄ (h : m ≤ n), (d.down h).hcell A i (y n) = y m

lemma compatible_cut (x : H D A i) :
    d.Compatible (fun n => d.cut A i n x) := fun _ _ h => d.down_hcell h x

end Tower

/-- Identification of diagram cohomology with the inverse limit. -/
structure Complete (p : ℕ) (D : J ⥤ SchFT R) : Prop where
  ext (d : Tower p D) {A : Cell J} {i : ℤ} {x y : H D A i}
    (h : ∀ n, d.cut A i n x = d.cut A i n y) : x = y
  lim (d : Tower p D) {A : Cell J} {i : ℤ} (y : ∀ n, H (d.diag n) A i)
    (h : d.Compatible y) : ∃ x : H D A i, ∀ n, d.cut A i n x = y n

namespace Complete

variable (h : Complete p D) {d : Tower p D} (σ : S →+* R)
  (g : ∀ n, H E A i →+ H (d.diag n) A i)
  (scal : ∀ n a x, g n (a • x) = ModPower.mk p (n + 1) (σ a) • g n x)
  (compat : ∀ x, d.Compatible (fun n => g n x))

include h scal compat in
lemma exists_integral : ∃ f : H E A i →ₛₗ[σ] H D A i,
    ∀ x n, d.cut A i n (f x) = g n x := by
  choose f hf using fun x => h.lim d _ (compat x)
  exact ⟨{
    toFun := f
    map_add' x y := h.ext d (by simp [hf])
    map_smul' a x := h.ext d (by simp [hf, scal, LinearMap.map_smulₛₗ])
  }, hf⟩

def integral : H E A i →ₛₗ[σ] H D A i := (h.exists_integral σ g scal compat).choose

lemma cut_integral (x) (n) :
    d.cut A i n (h.integral σ g scal compat x) = g n x :=
  (h.exists_integral σ g scal compat).choose_spec x n

end Complete

variable [Fact p.Prime]

lemma AbsPhi.reduce_cut {o : Op} {r : Power p R} (ψ : AbsPhi o r D A i)
    (h : HasCoord (Fam D)) (d : Tower p D) (x) (n) :
    d.cut A i n (ψ.φ x) =
      o.frob (r.pad (n + 1)) (d.coord h n) A i (d.cut A i n x) :=
  ψ.reduce _ rfl (d.map n) _ _

lemma Complete.absPhi_unique (c : Complete p D) (h : HasCoord (Fam D))
    {o : Op} {r : Power p R} (ψ ψ' : AbsPhi o r D A i) : ψ = ψ' :=
  AbsPhi.ext (LinearMap.ext fun _ => c.ext default <| by
    intro n
    rw [ψ.reduce_cut h, ψ'.reduce_cut h])

def AbsPhi.of_cut (o : Op) (r : Power p R) (h : HasCoord (Fam D))
    (d : Tower p D) (g : H D A i →ₛₗ[r.φ] H D A i)
    (hg : ∀ x n, d.cut A i n (g x) =
      o.frob (r.pad (n + 1)) (d.coord h n) A i (d.cut A i n x)) :
    AbsPhi o r D A i where
  φ := g
  reduce {S} _ s {σ} e {G} f k x := by
    obtain ⟨n, hn⟩ := s.nil
    have hn' : (p:S) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
    rw [← d.lift_hcell f _ (ModPower.factor_comp_mk p σ hn'), hg]
    rw [← o.frob_naturality _ s _ k _ (r.pad_factor s σ e hn'), Tower.lift_hcell]

lemma Complete.absPhi_nonempty (c : Complete p D) (o : Op) (r : Power p R)
    (h : HasCoord (Fam D)) (A : Cell J) (i : ℤ) :
    Nonempty (AbsPhi o r D A i) := by
  let d : Tower p D := default
  let g (n) := (o.frob (r.pad (n + 1)) (d.coord h n) A i).comp (d.cut A i n).toAddMonoidHom
  have eq (n) (x) :
      g n x = o.frob (r.pad (n + 1)) (d.coord h n) A i (d.cut A i n x) := rfl
  obtain ⟨f, hf⟩ := c.exists_integral r.φ g
    (fun n a x => by rw [eq, eq, LinearMap.map_smulₛₗ, hfrob_smul, Power.pad_mk])
    (fun x {m n} e => by
      dsimp only
      rw [eq, eq, ← o.frob_naturality _ _ _ (d.coord h m) _
        (r.pad_down (Nat.succ_le_succ e)), Tower.down_hcell])
  exact ⟨.of_cut o r h d f hf⟩

/-- The unique integral Frobenius operator in the complete case. -/
def Complete.phi (c : Complete p D) (o : Op) (r : Power p R)
    (h : HasCoord (Fam D)) (A : Cell J) (i : ℤ) : AbsPhi o r D A i :=
  Classical.choice (c.absPhi_nonempty o r h A i)


/-- Completeness under smooth projective hypotheses over a
Noetherian adically complete domain of characteristic zero. -/
class AdicSpec : Prop where
  complete (p : ℕ) [Fact p.Prime] {J : Type} [SmallCategory J]
    {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsAdicComplete (powerIdeal p R) R] [IsDomain R] [CharZero R]
    {D : J ⥤ SchFT R} (h : Good D) : Complete p D

end OAI.NumberTheory.Transcendence.Deep.Crys
