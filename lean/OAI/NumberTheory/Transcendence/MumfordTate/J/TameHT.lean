module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameTests
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameSpecAlgo
import OAI.NumberTheory.Transcendence.Groups.Group.Localization

/-!
# Filtered periods in the group; HT

Here `Z` is the comparison difference at p. Col/row conditions
for a period matrix correspond precisely to extending over BD⁺
after cocharacter normalization. Thus

* reducing that extended point gives HT;
* by the same equivalence, periods for each test representation
  also satisfy col/row conditions (used in Tame).

For Tame, we conclude here with `Tame.ILabelled.period`: that test period additionally
has bounded jet denominators (directly from comparing evaluations
of its polynomials in the original periods) and transforms correctly under inertia.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Deep Arith.Local
open Matrix hiding mul_inv_rev inv_zpow

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n} {ρ : GK K →* GL n ZHat} {G : Model n}
  {μ : Cochar n qbar} {z : GL n qbar}
variable {p : Nat.Primes} {ι : qbar →+* Qpbar p}

local notation "gm" => GeneralLinearGroup.map
local notation "into" => (AlgHom.toRingHom (BD.inc p))
local notation "baseBD" => (algebraMap (Qpbar p) (BD p))
local notation "basePlus" => (algebraMap (Qpbar p) (BDPlus p))
local notation:max "us " f:max => (Units.map (RingHom.toMonoidHom f))

namespace Tame

abbrev BasisTate (p : Nat.Primes) := Cyclo p (integers ℂ_[p])

def tUnit (e : BasisTate p) : (BD p)ˣ := Units.mk0 _ (BD.t_ne e)

def Positive (x : GL n (BD p)) : Prop :=
  x ∈ (gm into).range

theorem positive_iff (x : GL n (BD p)) :
    Positive x ↔ ∀ i, glEntries x i ∈ BD.fil p 0 := by
  simp_rw [BD.fil_zero]
  refine ⟨?_, exists_GL_map into (BD.inj p) x⟩
  rintro ⟨y, rfl⟩ i
  rw [glEntries_map]
  exact ⟨_, rfl⟩

theorem into_base (x : GL n (Qpbar p)) :
    gm into (gm basePlus x) = gm baseBD x :=
  Units.ext <| Matrix.ext fun _ _ => (BD.inc p).commutes _

def Columns (w : n → ℤ) (y : GL n (BD p)) : Prop :=
  (∀ i j, y.val i j ∈ BD.fil p (w j)) ∧
  (∀ i j, (y⁻¹).val i j ∈ BD.fil p (-w i))

private theorem columns_diag (w : n → ℤ) (e : BasisTate p) (y : GL n (BD p)) :
    Positive (y * weightDiag w (tUnit e)⁻¹) ↔ Columns w y := by
  rw [positive_iff, Prod.forall, Bool.forall_bool]
  simp only [Prod.forall, glEntries, mul_inv_rev, ← map_inv, inv_inv,
    Units.val_mul, weightDiag_val, mul_diagonal, diagonal_mul]
  refine and_congr (forall₂_congr fun i j => ?_) (forall₂_congr fun i j => ?_)
  · rw [mul_comm, inv_zpow, ← _root_.zpow_neg]
    simpa [tUnit] using BD.t_shift e (-w j) (w j) (y.val i j)
  · simpa [tUnit] using BD.t_shift e (w i) (-w i) ((y⁻¹).val i j)

theorem positive_normalize (χ : Cochar n (Qpbar p)) (e : BasisTate p)
    (x : GL n (BD p)) :
    Positive (x * (χ.map baseBD).hom (tUnit e)⁻¹) ↔
      Columns χ.1 (x * gm baseBD χ.2) := by
  rw [← columns_diag _ e, Cochar.hom, weightedBasisHom_apply, ← mul_assoc, ← mul_assoc]
  exact (gm into).range.mul_mem_cancel_right
    ((gm into).range.inv_mem ⟨_, into_base χ.2⟩)

def Z (X : Sys K n) (z : GL n qbar) (ι : qbar →+* Qpbar p) : GL n (BD p) :=
  (X.ppD p ι)⁻¹ * gm baseBD (gm ι z)

def A (X : Sys K n) (μ : Cochar n qbar) (z : GL n qbar) (ι : qbar →+* Qpbar p)
    (e : BasisTate p) : GL n (BD p) :=
  Z X z ι * ((μ.map ι).map baseBD).hom (tUnit e)⁻¹

theorem pEmbed_gl (x : GL n qbar) :
    gm (pEmbed p ι) (gm baseBD (gm ι x)) =
      gm (algebraMap qbar ℂ) x :=
  Units.ext <| Matrix.ext fun _ _ => pEmbed_alg p ι _

theorem pEmbed_cochar :
    ((μ.map ι).map baseBD).map (pEmbed p ι) = μ.base ℂ :=
  Prod.ext rfl (pEmbed_gl _)

def repQ (ρ : GK K →* GL n ZHat) (p : Nat.Primes) : GK K →* GL n (Qpbar p) :=
  (gm (Zp_Qpbar p)).comp (localRep ρ p)

def chiQ (p : Nat.Primes) : GQp p →* (Qpbar p)ˣ :=
  (us (Zp_Qpbar p)).comp (cyc p)

theorem act_tUnit (g : GQp p) (e : BasisTate p) :
    us (BD.act g).toRingHom (tUnit e) =
      us baseBD (chiQ p g) * tUnit e := by
  apply Units.ext
  change BD.act g (BD.t e) = _
  rw [BD.act_t_qp, IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) (BD p)]
  rfl

theorem act_base (g : GQp p) (x : GL n (Qpbar p)) :
    gm (BD.act g).toRingHom (gm baseBD x) = gm baseBD (gm g.toRingHom x) :=
  Units.ext <| Matrix.ext fun _ _ => BD.act_alg ..

end Tame

namespace TameSetup
open Tame

variable (h : TameSetup X ρ G μ z)
include h

theorem isGroup : G.IsGroup ℂ := G.isGroup_of_eq _ h.mt

theorem isGroup_bd (p : Nat.Primes) : G.IsGroup (BD p) := by
  obtain ⟨ι⟩ : Nonempty (qbar →+* Qpbar p) := ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩
  exact h.isGroup.of_injective _ (pEmbed p ι).injective

theorem μ_mem (t : ℂˣ) : (μ.base ℂ).hom t ∈ G.pts ℂ := by
  rw [h.mt]
  exact h.adapted.isMu.mem_mt _

theorem Z_mem : Z X z ι ∈ G.pts (BD p) := by
  have hp := h.torsor.pp_mem p ι
  rw [h.torsor.generic_qbar] at hp
  change _ ∈ X.mt RI.hod at hp
  rw [← G.map_mem_iff _ (pEmbed p ι).injective, h.mt, Z,
    map_mul, map_inv, h.dr.map_ppD, pEmbed_gl]
  simpa [mul_assoc] using
    (X.mt RI.hod).mul_mem ((X.mt RI.hod).inv_mem hp) h.adapted.torsor

theorem μ_mem_bd (t) : ((μ.map ι).map baseBD).hom t ∈ G.pts (BD p) := by
  rw [← G.map_mem_iff _ (pEmbed p ι).injective, Cochar.map_hom, pEmbed_cochar]
  exact h.μ_mem _

theorem A_mem (e) : A X μ z ι e ∈ G.pts (BD p) :=
  (h.isGroup_bd p).mul_mem h.Z_mem (h.μ_mem_bd _)

theorem localRep_eq (p : Nat.Primes) (g) :
    gm PadicInt.Coe.ringHom (localRep ρ p g) = X.rhoAdic p g := by
  refine (X.rhoAdic_eq_of_map ?_).symm
  rw [h.realizes]
  rfl

theorem repQ_bd (g) :
    gm baseBD (repQ ρ p g) = gm (algebraMap ℚ_[p] (BD p)) (X.rhoAdic p g) := by
  rw [← h.localRep_eq]
  exact Units.ext <| Matrix.ext fun _ _ =>
    (IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) (BD p) _).symm

theorem act_Z (g : GQp p) (hg : g ∈ localGal K ι)
    (hz : gm g.toRingHom (gm ι z) = gm ι z) :
    gm (BD.act g).toRingHom (Z X z ι) =
      gm baseBD (repQ ρ p (resK K ι ⟨g, hg⟩))⁻¹ * Z X z ι := by
  rw [Z, map_mul, map_inv, act_base, hz]
  have per := h.dr.equivariant p ι ⟨g, hg⟩
  simp only at per
  rw [per, mul_inv_rev, ← h.repQ_bd, mul_assoc, map_inv]

theorem act_A (g : GQp p) (hg : g ∈ localGal K ι)
    (hz : gm g.toRingHom (gm ι z) = gm ι z)
    (hm : (μ.map ι).map g.toRingHom = μ.map ι)
    (e : BasisTate p) :
    gm baseBD (repQ ρ p (resK K ι ⟨g, hg⟩)) *
      gm (BD.act g).toRingHom (A X μ z ι e) =
    A X μ z ι e * gm baseBD ((μ.map ι).hom (chiQ p g)⁻¹) := by
  have sq : ((μ.map ι).map baseBD).map (BD.act g).toRingHom =
      ((μ.map ι).map g.toRingHom).map baseBD :=
    Prod.ext rfl (act_base ..)
  rw [A, map_mul, h.act_Z g hg hz, map_inv, mul_assoc (_⁻¹), mul_inv_cancel_left,
    Cochar.map_hom, map_inv, act_tUnit, mul_inv_rev, sq, hm, Cochar.map_hom,
    map_inv _ (chiQ p g),
    map_mul, mul_assoc]

theorem basis_col_mem (j) :
    pEmbedAlg p ι ∘ (gm ι (z * μ.2)).val.col j ∈ X.FdR RI.hod (μ.1 j) := by
  rw [h.adapted.fil]
  intro i hi
  let B := gm (algebraMap qbar ℂ) (z * μ.2)
  rw [show pEmbedAlg p ι ∘ (gm ι (z * μ.2)).val.col j = B.val.col j from
     funext fun _ => pEmbedAlg_ι .., map_inv]
  change ((B⁻¹).val * B.val) i j = 0
  rw [Units.inv_mul, Matrix.one_apply_ne (ne_of_apply_ne _ hi.ne)]

theorem basis_row (i) :
    ∀ v ∈ X.FdR RI.hod (1 - (-μ.1 i)),
      (pEmbedAlg p ι ∘ (gm ι (z * μ.2)⁻¹).val.row i) ⬝ᵥ v = 0 := by
  intro v hv
  rw [show pEmbedAlg p ι ∘ (gm ι (z * μ.2)⁻¹).val.row i =
    (gm (algebraMap qbar ℂ) (z * μ.2)⁻¹).val.row i
    from funext fun _ => pEmbedAlg_ι ..]
  exact (h.adapted.fil _ _).mp hv i (by omega)

theorem positive_A (e) : Positive (A X μ z ι e) := by
  rw [A, positive_normalize, Z, mul_assoc, ← map_mul]
  change Columns μ.1 (_ * gm baseBD (_ * gm ι μ.2))
  rw [← map_mul]
  constructor
  · intro i j
    exact (h.dr.filtered p ι).col _ _ (h.basis_col_mem j) i
  · intro i j
    rw [mul_inv_rev, inv_inv, ← map_inv, ← map_inv]
    exact (h.dr.filtered p ι).row _ _ (h.basis_row i) j

theorem hasHT {D : Subgroup (GQp p)}
    (le : D ≤ localGal K ι)
    (hz : ∀ g ∈ D, gm g.toRingHom (gm ι z) = gm ι z)
    (hm : ∀ g ∈ D, (μ.map ι).map g.toRingHom = μ.map ι) :
    HasHT G μ ρ p ι D := by
  let e : BasisTate p := FontaineBase.root p _
  let θ := GeneralLinearGroup.map (n := n) (BDPlus.θ p).toRingHom
  obtain ⟨U, hU⟩ := h.positive_A (ι := ι) e
  have mem : U ∈ G.pts (BDPlus p) := (G.map_mem_iff into (BD.inj p)).mp (hU.symm ▸ h.A_mem e)
  refine ⟨le, hm, θ U, G.map_mem _ mem, ?_⟩
  intro g hg
  let r := repQ ρ p (resK K ι ⟨g, le hg⟩)
  have eq : gm basePlus r * gm (BDPlus.act g).toRingHom U =
      U * gm basePlus ((μ.map ι).hom (chiQ p g)⁻¹) := by
    apply show Function.Injective (GeneralLinearGroup.map (n := n) into) from
      Units.map_injective (Matrix.map_injective (BD.inj p))
    have sq : gm into (gm (BDPlus.act g).toRingHom U) =
        gm (BD.act g).toRingHom (gm into U) :=
      Units.ext <| Matrix.ext fun _ _ => (BD.act_inc ..).symm
    rw [map_mul, map_mul, sq, into_base, into_base, hU]
    exact h.act_A g (le hg) (hz g hg) (hm g hg) e
  replace eq := congrArg θ eq

  have base (x) : θ (gm basePlus x) = gm (algebraMap (Qpbar p) ℂ_[p]) x :=
    Units.ext <| Matrix.ext fun _ _ => (BDPlus.θ p).commutes _
  have act : θ (gm (BDPlus.act g).toRingHom U) = gm (galCp p g) (θ U) :=
    Units.ext <| Matrix.ext fun _ _ => BDPlus.θ_act ..
  rw [map_mul, map_mul, base, base, act, Cochar.map_hom, map_inv] at eq
  exact eq

omit h in
private theorem exists_open_fix (x : GL n (Qpbar p)) :
    ∃ D : Subgroup (GQp p), IsOpen (D : Set (GQp p)) ∧
      ∀ g ∈ D, gm g.toRingHom x = x := by
  refine ⟨⨅ i, ⨅ j, MulAction.stabilizer (GQp p) (x.val i j), ?_, ?_⟩
  · simp only [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      stabilizer_isOpen_of_isIntegral _
  · intro g hg
    simp only [Subgroup.mem_iInf] at hg
    exact Units.ext <| Matrix.ext hg

theorem ht [NumberField K] : HT G μ ρ := by
  intro q j
  obtain ⟨D, o, a⟩ := exists_open_fix (gm j z)
  obtain ⟨E, oe, b⟩ := exists_open_fix (μ.map j).2
  exact ⟨localGal K j ⊓ (D ⊓ E), (isOpen_localGal K j).inter (o.inter oe),
    h.hasHT inf_le_left (fun g hg => a g hg.2.1) (fun g hg => Prod.ext rfl (b g hg.2.2))⟩

end TameSetup

/-! ## Period calculations for test representations

A period matrix over BD, with filtration, inertia and jet properties.
Here we don't yet specialize. The matrix transformed by the representation
(in the inertia rule) is lifted over the unramified integers.
-/

variable {m : Type} [DecidableEq m] [Fintype m] {d : ℕ}

namespace Tame

abbrev U (p : Nat.Primes) : Type := integers (unram p)

def U.toBD (p : Nat.Primes) : U p →+* BD p :=
  (algebraMap (Qpbar p) (BD p)).comp (algebraMap (U p) (Qpbar p))

theorem U.zp (x : ℤ_[p]) :
    algebraMap (U p) (Qpbar p) (algebraMap ℤ_[p] (U p) x) = Zp_Qpbar p x := rfl

theorem U.unram (x : U p) : algebraMap (U p) (Qpbar p) x ∈ unram p := x.val.prop

theorem U.fixed {g} (hg : g ∈ inertia p) (x : U p) :
    g (algebraMap (U p) (Qpbar p) x) = algebraMap (U p) (Qpbar p) x :=
  (mem_unram p).mp (U.unram x) g hg

theorem U.fixedBD {g} (hg : g ∈ inertia p) (x : U p) :
    BD.act g (U.toBD p x) = U.toBD p x :=
  (BD.act_alg _ _).trans (congrArg baseBD (U.fixed hg x))

section
variable {R O₀ : Type} [CommRing R] [CommRing O₀]

/-- A denominator for the matrix and inverse matrix at once. -/
def Scaled (S : Subring R) (t : R) (x : GL n R) : Prop :=
  ∀ i, t * glEntries x i ∈ S

namespace Scaled

variable {S : Subring R} {t t' : R} {x y : GL n R}

theorem inv (hx : Scaled S t x) : Scaled S t x⁻¹ := by
  rintro ⟨(_ | _), i, j⟩
  · exact hx (true, i, j)
  · exact hx (false, i, j)

private theorem mul_entry (hx : Scaled S t x) (hy : Scaled S t' y) (i j : n) :
    t * t' * (x * y).val i j ∈ S := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  refine S.sum_mem fun k _ => ?_
  rw [mul_mul_mul_comm]
  exact S.mul_mem (hx (false, i, k)) (hy (false, k, j))

theorem mul (hx : Scaled S t x) (hy : Scaled S t' y) :
    Scaled S (t * t') (x * y) := by
  rintro ⟨(_ | _), i, j⟩
  · exact hx.mul_entry hy i j
  · change _ * ((x * y)⁻¹).val i j ∈ _
    rw [mul_inv_rev, mul_comm t]
    exact hy.inv.mul_entry hx.inv i j

theorem pow_mono {a b : ℕ} (hx : Scaled S (t ^ a) x) (ht : t ∈ S)
    (hab : a ≤ b) : Scaled S (t ^ b) x := by
  intro i
  rw [← Nat.sub_add_cancel hab, pow_add, mul_assoc]
  exact S.mul_mem (S.pow_mem ht _) (hx i)

theorem mul_map (hx : Scaled S t x)
    {f : O₀ →+* R} (hf : ∀ v, f v ∈ S) (z : GL n O₀) :
    Scaled S t (x * gm f z) := by
  rw [← mul_one t]
  refine hx.mul fun i => ?_
  rw [one_mul, glEntries_map]
  exact hf _

theorem test (hx : Scaled S t x) (ht : t ∈ S)
    {f : O₀ →+* R} (hf : ∀ v, f v ∈ S)
    {ν : Cochar n R} {w : m → ℤ} {r : Test n m d O₀}
    (valid : (r.map f).Valid w G ν)
    (mem : x ∈ G.pts R) :
    Scaled S (t ^ d) (valid.gl mem) := by
  have both (z) (hz : Scaled S t z) (i j) :
      t ^ d * (r.map f).eval z i j ∈ S := by
    rw [Test.scaled_eval]
    refine S.sum_mem fun a _ => S.mul_mem (hf _) (S.prod_mem fun k _ => ?_)
    cases a k with
    | some _ => exact hz _
    | none => change t * 1 ∈ S; rwa [mul_one]
  rintro ⟨(_ | _), i, j⟩
  · exact both x hx i j
  · exact both x⁻¹ hx.inv i j

end Scaled
end

variable {w : m → ℤ} {r : Test n m d (U p)}

private theorem positive_scaled (x : GL n (BD p)) :
    Positive x ↔ Scaled (into).range 1 x := by
  simp only [positive_iff, BD.fil_zero, Scaled, one_mul]
  rfl

theorem Positive.test {x} (hx : Positive x)
    {ν : Cochar n (BD p)}
    (valid : (r.map (U.toBD p)).Valid w G ν)
    (mem : x ∈ G.pts (BD p)) :
    Positive (valid.gl mem) := by
  rw [positive_scaled] at hx ⊢
  rw [← one_pow d]
  refine hx.test (into).range.one_mem ?_ valid mem
  exact fun v => ⟨_, (BD.inc p).commutes (algebraMap (U p) (Qpbar p) v)⟩

def BdPeriod (w : m → ℤ) (N L : ℕ)
    (M : inertia p → Matrix m m (U p)) : Prop :=
  ∃ (e : BasisTate p) (Y : GL m (BD p)),
    Columns w Y ∧
    Scaled (BD.jetInt p L) (BD.t e ^ N) Y ∧
    ∀ g, Y.val.map (BD.act g.val) = (M g).map (U.toBD p) * Y.val

omit [DecidableEq n] [Fintype n] in
theorem Test.map_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (a : Test n m d R) (f : R →+* S) (g : S →+* T) :
    (a.map f).map g = a.map (g.comp f) := rfl

private theorem test_act
    {ν : Cochar n (BD p)}
    (valid : (r.map (U.toBD p)).Valid w G ν)
    {x} (hx : x ∈ G.pts (BD p))
    {y : GL n (U p)} (hy : gm (U.toBD p) y ∈ G.pts (BD p))
    (g : inertia p)
    (eq : gm (BD.act g.val).toRingHom x = gm (U.toBD p) y * x) :
    (valid.gl hx * gm (U.toBD p) r.2).val.map (BD.act g.val) =
      (r.eval y).map (U.toBD p) * (valid.gl hx * gm (U.toBD p) r.2).val := by
  let f := (BD.act g.val).toRingHom
  have sq : f.comp (U.toBD p) = U.toBD p := RingHom.ext (U.fixedBD g.prop)
  have basis : (gm (U.toBD p) r.2).val.map f = (gm (U.toBD p) r.2).val :=
    Matrix.ext fun _ _ => U.fixedBD g.prop _
  change Matrix.map _ f = _
  rw [Units.val_mul, Matrix.map_mul, basis, valid.gl_val, Test.eval_map, Test.map_map, sq,
    eq, valid.mul hy hx, mul_assoc, Test.eval_map]

private theorem test_columns
    {ν : Cochar n (BD p)}
    (valid : (r.map (U.toBD p)).Valid w G ν)
    {x} (hx : x ∈ G.pts (BD p))
    (e : BasisTate p)
    (pos : Positive (x * ν.hom (tUnit e)⁻¹)) :
    Columns w (valid.gl hx * gm (U.toBD p) r.2) := by
  let χ : Cochar m (Qpbar p) := (w, gm (algebraMap (U p) (Qpbar p)) r.2)
  have weight (t) : valid.gl (valid.mem t) = (χ.map baseBD).hom t :=
    Units.ext (valid.weights t)
  apply (positive_normalize χ e (valid.gl hx)).mp
  rw [← weight, ← valid.gl_mul]
  exact pos.test valid _

def GalMat (α : inertia p →* GL n ℤ_[p]) (r : Test n m d (U p)) (g : inertia p) :=
  r.eval (gm (algebraMap ℤ_[p] (U p)) (α g))⁻¹

/-- Local labelled period data, written with right transformation. -/
def Labelled (G : Model n) (μ : Cochar n qbar) (N L : ℕ)
    (ι : qbar →+* Qpbar p) {H : Subgroup (GQp p)} (σ : H → GL n ℚ_[p]) : Prop :=
  ∃ (e : BasisTate p) (Y : GL n (BD p)), Y ∈ G.pts (BD p) ∧
    Scaled (BD.jetInt p L) (BD.t e ^ N) Y ∧
    Positive ((((μ.map ι).base (BD p)).hom (tUnit e)) * Y) ∧
    ∀ g : H, g.val ∈ inertia p →
      gm (BD.act g.val).toRingHom Y = Y * gm (algebraMap ℚ_[p] (BD p)) (σ g)

/-- Inertia specialization of `Labelled`. -/
abbrev ILabelled (G : Model n) (μ : Cochar n qbar) (N L : ℕ)
    (ι : qbar →+* Qpbar p) (α : inertia p →* GL n ℤ_[p]) : Prop :=
  Labelled G μ N L ι fun g => gm PadicInt.Coe.ringHom (α g)

theorem ILabelled.period {N L N₀ : ℕ} {α : inertia p →* GL n ℤ_[p]}
    (data : ILabelled G μ N₀ L ι α)
    (jetU : ∀ v, U.toBD p v ∈ BD.jetInt p L)
    (grp : G.IsGroup (BD p))
    (mem : ∀ g, α g ∈ G.pts ℤ_[p])
    (valid : (r.map (U.toBD p)).Valid w G ((μ.map ι).map baseBD))
    (bound : N₀ * d ≤ N) :
    BdPeriod w N L (GalMat α r) := by
  obtain ⟨e, Y, hY, hx, pos, act⟩ := data
  have h := grp.inv_mem hY
  refine ⟨e, valid.gl h * gm (U.toBD p) r.2,
    test_columns valid h e ?_, ?_, ?_⟩
  · rw [map_inv, ← mul_inv_rev]
    exact (gm into).range.inv_mem pos
  · refine Scaled.pow_mono ?_ (BD.jetInt_t e) bound
    rw [pow_mul]
    exact (hx.inv.test ((BD.jetInt p L).pow_mem (BD.jetInt_t e) _) jetU valid h).mul_map jetU _
  · intro g
    refine test_act valid h ?_ g ?_
    · rw [map_inv]
      exact grp.inv_mem (G.map_mem _ (G.map_mem _ (mem g)))
    · rw [map_inv, act g g.prop, map_inv, mul_inv_rev]
      have sq : gm (U.toBD p) (gm (algebraMap ℤ_[p] (U p)) (α g)) =
          gm (algebraMap ℚ_[p] (BD p)) (gm PadicInt.Coe.ringHom (α g)) :=
        Units.ext <| Matrix.ext fun _ _ =>
          (IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) (BD p) _).symm
      rw [sq]

end Tame

namespace TameSetup
open Tame

variable (h : TameSetup X ρ G μ z)
include h

theorem labelled {N L : ℕ} (jet : JetOk X N L p)
    (jetU : ∀ v, U.toBD p v ∈ BD.jetInt p L)
    (hu : inertia p ≤ localGal K ι)
    (hz : gm ι z ∈ (gm (algebraMap (U p) (Qpbar p))).range) :
    ILabelled G μ N L ι ((localRep ρ p).comp ((resK K ι).comp (Subgroup.inclusion hu))) := by
  obtain ⟨zu, hzu⟩ := hz
  obtain ⟨e, j⟩ := jet ι
  refine ⟨e, (Z X z ι)⁻¹, (h.isGroup_bd p).inv_mem h.Z_mem, ?_, ?_, ?_⟩
  · unfold Z
    rw [← hzu]
    exact ((Scaled.inv j).mul_map jetU zu).inv
  · have := (gm into).range.inv_mem (h.positive_A (ι := ι) e)
    rw [A, mul_inv_rev, map_inv, inv_inv] at this
    exact this
  · intro g hg
    simp only [MonoidHom.comp_apply]
    rw [map_inv, h.act_Z g.val (hu hg), mul_inv_rev, map_inv, inv_inv, h.repQ_bd, h.localRep_eq]
    · rfl
    · rw [← hzu]
      exact Units.ext <| Matrix.ext fun _ _ => U.fixed hg _

end TameSetup

namespace Tame

/-- Validity need only be checked in characteristic zero with
the original coefficients. -/
theorem valid_bd {w : m → ℤ} {r : Test n m d (U p)} {r₀ : Test n m d qbar}
    (hv : (r₀.map (algebraMap qbar ℂ)).Valid w G (μ.base ℂ))
    (he : r.map (algebraMap (U p) (Qpbar p)) = r₀.map ι) :
    (r.map (U.toBD p)).Valid w G ((μ.map ι).map baseBD) := by
  apply Test.Valid.of_injective _ (pEmbed p ι).injective
  rw [pEmbed_cochar, U.toBD, ← Test.map_map, he, Test.map_map, Test.map_map,
    show ((pEmbed p ι).comp baseBD).comp ι = algebraMap qbar ℂ from RingHom.ext (pEmbed_alg p ι)]
  exact hv

end Tame
end OAI.NumberTheory.Transcendence.MumfordTate.J
