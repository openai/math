module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
public import OAI.NumberTheory.Transcendence.Arith.Local.Unramified

/-!
# Scalar action of strict p-rings and unramified fields

For unramified scalars (general `StrictBase`) we give canonical unique lifts
into the period rings `Ainf` and `PD`. These are compatible with Frobenius,
functoriality and augmentations.

The main instance of interest is the maximal unramified extension in
Qpbar. We provide compatibility across integral and rational period rings,
in particular with the algebraic closure included in the de Rham ring.
We obtain containment of this field in `BC`, with the ring's Frobenius
acting on it by arithmetic Frobenius. Also a specialization `BC.scalar`
to the local field at an unramified place, fixed by the corresponding
Frobenius power.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

/-- A ring whose p-adic completion is a strict p-ring (regularity
assumed already before completion). -/
class StrictBase (p : ℕ) (A : Type*) [CommRing A] : Prop where
  regular : IsRegular (p : A)
  perfect : Function.Bijective (fun x : Red p A => x ^ p)

variable {p : ℕ} [Fact p.Prime]
variable {A B R S : Type*} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
variable [StrictBase p A] [StrictBase p B]

namespace StrictBase

lemma tilt_bij : Function.Bijective (Tilt.atN (p:=p) (R:=A) 0) := by
  constructor
  · intro x y h
    apply Tilt.ext
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      apply perfect.injective
      simpa only [Tilt.rule] using ih
  · choose u hu using perfect (p:=p) (A:=A) |>.surjective
    intro x
    exact ⟨Tilt.seq (fun n => u^[n] x) (fun n => by rw [Function.iterate_succ_apply']; exact hu _),
      Tilt.at_seq _ _ _⟩

lemma theta_bij : Function.Bijective (Ainf.θ (p:=p) (R:=A)) := by
  constructor
  · refine (Ainf.whole p A).injective _ (by
      rw [map_natCast]; exact PadicFinish.regular regular) (fun x h => ?_)
    rw [map_natCast, ← PadicFinish.mod₀_zero, ← Ainf.θ₀_eq, Ainf.θ₀_red,
      map_eq_zero_iff _ tilt_bij.injective] at h
    exact Ainf.red_zero.mp h
  · refine (Ainf.whole p A).surj _ (by rw [map_natCast]; exact PadicFinish.whole p A)
      (fun y => ?_)
    obtain ⟨x,hx⟩ := tilt_bij.surjective (PadicFinish.mod₀ y)
    obtain ⟨z,rfl⟩ := Ainf.red_surj x
    exact ⟨z, by rw [map_natCast, ← PadicFinish.mod₀_zero, map_sub, ← Ainf.θ₀_eq,
      Ainf.θ₀_red, hx, sub_self]⟩

/-- Maps into a complete ring determined by reductions, even up to Frobenius. -/
lemma ext_pow (hs : Whole (p : R)) {f g : A →+* R}
    (h : ∀ a, redPow p R (f a) = redPow p R (g a)) (a) : f a = g a := by
  have H (x) : redPow p R (PadicFinish.lift f hs x) =
      redPow p R (PadicFinish.lift g hs x) :=
    PadicFinish.ext (f:=(redPow p R).comp (PadicFinish.lift f hs))
      (g:=(redPow p R).comp (PadicFinish.lift g hs)) (Red.whole_one p R) (fun b => by
        simpa only [RingHom.comp_apply, PadicFinish.lift_of] using h b) x
  rw [← PadicFinish.lift_of f hs, ← PadicFinish.lift_of g hs]
  obtain ⟨x,hx⟩ := theta_bij.surjective (PadicFinish.of p A a)
  rw [← hx]
  refine Ainf.ext (f:=(PadicFinish.lift f hs).comp Ainf.θ)
    (g:=(PadicFinish.lift g hs).comp Ainf.θ) hs (fun t => ?_) x
  obtain ⟨u,rfl⟩ := Tilt.fr.surjective t
  rw [Tilt.fr_eq, map_pow Ainf.teich, map_pow _ _ p, map_pow ((PadicFinish.lift g hs).comp _)]
  simpa only [RingHom.comp_apply, redPow_apply] using H (Ainf.θ (Ainf.teich u))

lemma ext_mod (hs : Whole (p : R)) {f g : A →+* R}
    (h : ∀ a, Red.of p R (f a) = Red.of p R (g a)) (a) : f a = g a :=
  ext_pow hs (fun a => by rw [redPow_apply, redPow_apply, map_pow, map_pow, h]) a

lemma ext_pd (hs : Whole (p : R)) {I : Ideal R} (d : DividedPowers I)
    {f g : A →+* R} (h : ∀ a, f a - g a ∈ I) (a) : f a = g a :=
  ext_pow hs (fun a => by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
    exact pd_redPow d (h a)) a

end StrictBase

namespace Ainf

variable (p)

/-- Canonical lift of unramified scalars. -/
def scalar (f : A →+* R) : A →+* Ainf p R :=
  (map p f).comp
    ((RingEquiv.ofBijective θ StrictBase.theta_bij).symm.toRingHom.comp (PadicFinish.of p A))

lemma θ_scalar (f : A →+* R) (a) :
    θ (scalar p f a) = PadicFinish.of p R (f a) := by
  let e := RingEquiv.ofBijective θ (StrictBase.theta_bij (p:=p) (A:=A))
  change θ (map p f (e.symm (PadicFinish.of p A a))) = _
  rw [θ_map]
  change PadicFinish.map p f (e (e.symm _)) = _
  rw [e.apply_symm_apply, PadicFinish.map_of]

lemma θ₀_scalar (f : A →+* R) (a) :
    θ₀ (scalar p f a) = Red.of p R (f a) := by
  rw [θ₀_eq, θ_scalar, PadicFinish.mod₀_of]

variable {p}

lemma ext_strict {f g : A →+* Ainf p R}
    (h : ∀ a, θ₀ (f a) = θ₀ (g a)) (a) : f a = g a := by
  have he (n a) : Tilt.atN n (red (f a)) = Tilt.atN n (red (g a)) := by
    induction n generalizing a with
    | zero => rw [← θ₀_red, ← θ₀_red, h]
    | succ n ih =>
      refine StrictBase.ext_pow (Red.whole_one p R)
        (f:=(Tilt.atN (n+1)).comp (red.comp f))
        (g:=(Tilt.atN (n+1)).comp (red.comp g)) (fun a => ?_) a
      simp only [RingHom.comp_apply, redPow_apply, Tilt.rule, ih]
  refine StrictBase.ext_mod (whole p R) (fun a => ?_) a
  rw [← sub_eq_zero, ← map_sub, Red.zero, ← red_zero, map_sub, sub_eq_zero]
  exact Tilt.ext (fun n => he n a)

variable (p)

lemma map_scalar (g : R →+* S) (f : A →+* R) (a) :
    map p g (scalar p f a) = scalar p (g.comp f) a := by
  refine ext_strict (f:=(map p g).comp (scalar p f)) (fun a => ?_) a
  rw [RingHom.comp_apply, θ₀_map, θ₀_scalar, Red.map_of, θ₀_scalar, RingHom.comp_apply]

lemma scalar_pre (g : B →+* R) (f : A →+* B) (a) :
    scalar p g (f a) = scalar p (g.comp f) a :=
  ext_strict (f:=(scalar p g).comp f)
    (fun a => by rw [RingHom.comp_apply, θ₀_scalar, θ₀_scalar, RingHom.comp_apply]) a

lemma φ_scalar {f g : A →+* R} (h : ∀ a, (p : R) ∣ f a ^ p - g a) (a) :
    φ (scalar p f a) = scalar p g a := by
  refine ext_strict (f:=φ.toRingHom.comp (scalar p f)) (fun a => ?_) a
  change θ₀ (φ (scalar p f a)) = _
  rw [θ₀_φ, θ₀_scalar, θ₀_scalar, ← map_pow, ← sub_eq_zero, ← map_sub]
  exact Red.zero.mpr (h a)

end Ainf

namespace PD

variable [FontaineBase p R] [FontaineBase p S]
variable (p) (L N : ℕ∞)

def scalar (f : A →+* R) : A →+* PD p R L N :=
  (of L N).comp (Ainf.scalar p f)

lemma scalar_eq (f : A →+* R) (a) : scalar p L N f a = of L N (Ainf.scalar p f a) :=
  by rfl

lemma map_scalar (g : R →+* S) (f : A →+* R) (a) :
    map p L N g (scalar p L N f a) = scalar p L N (g.comp f) a := by
  rw [scalar_eq, map_of, Ainf.map_scalar, scalar_eq]

lemma scalar_pre (g : B →+* R) (f : A →+* B) (a) :
    scalar p L N g (f a) = scalar p L N (g.comp f) a := by
  rw [scalar_eq, Ainf.scalar_pre, scalar_eq]

lemma φ_scalar {f g : A →+* R} (h : ∀ a, (p : R) ∣ f a ^ p - g a) (a) :
    φ (scalar p ⊤ N f a) = scalar p ⊤ N g a := by
  rw [scalar_eq, φ_of, Ainf.φ_scalar p h, scalar_eq]

variable {p L N}

lemma lower_scalar {L' N'} (hl : L' ≤ L) (hn : N' ≤ N) (f : A →+* R) (a) :
    lower hl hn (scalar p L N f a) = scalar p L' N' f a := by
  rw [scalar_eq, lower_of, scalar_eq]

lemma θ_scalar (hl : 0 < L) (f : A →+* R) (a) :
    θ hl (scalar p L ⊤ f a) = PadicFinish.of p R (f a) := by
  rw [scalar_eq, θ_of, Ainf.θ_scalar]

lemma θ₀_scalar (hl : 0 < L) (hn : 0 < N) (f : A →+* R) (a) :
    θ₀ hl hn (scalar p L N f a) = Red.of p R (f a) := by
  rw [scalar_eq, θ₀_of, Ainf.θ₀_scalar]

lemma θmod_scalar (hl : 0 < L) (n) (f : A →+* R) (a) :
    θmod hl n (scalar p L n f a) = Red.of (p^n) R (f a) := by
  rw [scalar_eq, θmod_of, Ainf.θmod_eq, Ainf.θ_scalar, PadicFinish.mod_of]

lemma ext_strict (hl : 0 < L) (hn : 0 < N) {f g : A →+* PD p R L N}
    (h : ∀ a, θ₀ hl hn (f a) = θ₀ hl hn (g a)) (a) : f a = g a :=
  StrictBase.ext_pd (whole p R L N) (dpJ p R L N)
    (fun a => (θ₀_eq hl hn _ _).mp (h a)) a

end PD

open Arith.Local

omit [Fact p.Prime] in
lemma StrictBase.of_frob {A : Type*} [CommRing A] (h : IsRegular (p : A))
    (σ : A ≃+* A) (hs : ∀ x, (p : A) ∣ σ x - x^p) :
    StrictBase p A where
  regular := h
  perfect := by
    have hf (x : A) : Red.of p A (σ x) = Red.of p A x ^ p := by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]
      exact Red.zero.mpr (hs x)
    constructor
    · intro x y e
      obtain ⟨x,rfl⟩ := Red.surj p A x
      obtain ⟨y,rfl⟩ := Red.surj p A y
      have he : Red.of p A (σ x) = Red.of p A (σ y) := by rw [hf,hf]; exact e
      have ht := congrArg (Red.map p σ.symm.toRingHom) he
      simpa [Red.map_of] using ht
    · intro x
      obtain ⟨x,rfl⟩ := Red.surj p A x
      obtain ⟨x,rfl⟩ := σ.surjective x
      exact ⟨_,(hf x).symm⟩

instance : StrictBase p (integers (unram p)) := by
  obtain ⟨g,hg⟩ := exists_geoFrob p
  exact StrictBase.of_frob (PA.reg_int p _)
    (MulSemiringAction.toRingEquiv _ _ g⁻¹) hg.dvd_unram

instance : StrictBase p (integers (completedUnram p)) := by
  obtain ⟨g,hg⟩ := exists_geoFrob p
  exact StrictBase.of_frob (PA.reg_int p _)
    (MulSemiringAction.toRingEquiv _ _ g⁻¹) hg.dvd_completedUnram

local notation "K₀" => unram p
local notation "W" => integers K₀
local notation "O" => integers ℂ_[p]

namespace PA

lemma unram_ext {f g : K₀ →+* R}
    (h : ∀ a : W, f a = g a) (x) : f x = g x :=
  (inversion_int p K₀).ext h x

lemma unram_ext_alg [Algebra ℚ_[p] R] {f g : K₀ →ₐ[ℚ_[p]] R}
    (h : ∀ a : W, f a = g a) (x) : f x = g x :=
  unram_ext (f:=f.toRingHom) (g:=g.toRingHom) h x

lemma unram_lift [Algebra ℚ_[p] R] (f : W →+* R)
    (h : ∀ c : ℤ_[p], f (algebraMap ℤ_[p] W c) =
      algebraMap ℚ_[p] R (algebraMap ℤ_[p] ℚ_[p] c)) :
    ∃ g : K₀ →ₐ[ℚ_[p]] R, ∀ a : W, g a = f a := by
  have u : IsUnit (f p) := by rw [map_natCast]; exact qp_unit p R
  let g := (inversion_int p K₀).lift f u
  have hg (a : W) : g (algebraMap W K₀ a) = f a :=
    (inversion_int p K₀).lift_of _ _ _
  have comm (x : ℚ_[p]) : g (algebraMap ℚ_[p] K₀ x) = algebraMap ℚ_[p] R x := by
    refine (inv_Qp p).ext (i:=g.comp (algebraMap ℚ_[p] K₀)) (fun a => ?_) x
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply ℤ_[p] W K₀, hg, h]
  exact ⟨{g with commutes' := comm},hg⟩

end PA

namespace BT

variable [FontaineBase p R] [FontaineBase p S]
variable {L L' : ℕ∞}

private lemma unram_ex (L : ℕ∞) (f : W →+* R) :
    ∃ g : K₀ →ₐ[ℚ_[p]] BT p R L, ∀ a : W, g a = inc (PD.scalar p L ⊤ f a) := by
  apply PA.unram_lift (inc.toRingHom.comp (PD.scalar p L ⊤ f))
  intro c
  change inc (PD.scalar _ _ _ _ _) = _
  rw [(PD.whole _ _ _ _).map_zp, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

def unram (L : ℕ∞) (f : W →+* R) : K₀ →ₐ[ℚ_[p]] BT p R L :=
  (unram_ex L f).choose

lemma unram_int (L) (f : W →+* R) (a : W) :
    unram L f a = inc (PD.scalar p L ⊤ f a) :=
  (unram_ex L f).choose_spec a

lemma unram_of (L) (f : W →+* R) (a : W) :
    unram L f a = of L (Ainf.scalar p f a) := by
  rw [unram_int, PD.scalar_eq, inc_of]

lemma lower_unram (hl : L' ≤ L) (f : W →+* R) (x) :
    lower hl (unram L f x) = unram L' f x :=
  PA.unram_ext_alg (f:=(lower hl).comp (unram L f))
    (fun a => by rw [AlgHom.comp_apply, unram_of, unram_of, lower_of]) x

lemma map_unram (g : R →+* S) (f : W →+* R) (x) :
    map p L g (unram L f x) = unram L (g.comp f) x :=
  PA.unram_ext_alg (f:=(map p L g).comp (unram L f))
    (fun a => by rw [AlgHom.comp_apply, unram_of, unram_of, map_of, Ainf.map_scalar]) x

lemma φ_unram_int {g : GQp p} (hg : IsGeoFrob g p) (f : W →+* R) (a : W) :
    φ (unram ⊤ f a) = unram ⊤ f (g⁻¹ • a : W) := by
  let σ := MulSemiringAction.toRingHom (GQp p) W g⁻¹
  have h (a : W) : (p : R) ∣ f a ^ p - (f.comp σ) a := by
    rw [RingHom.comp_apply, ← map_pow, ← map_sub, ← map_natCast f]
    apply map_dvd
    exact (dvd_sub_comm.mp (hg.dvd_unram a))
  change _ = unram ⊤ f (σ a)
  rw [unram_of, unram_of, φ_of, Ainf.φ_scalar p h, Ainf.scalar_pre]

lemma φ_unram {g : GQp p} (hg : IsGeoFrob g p) (f : W →+* R) (x) :
    φ (unram ⊤ f x) = unram ⊤ f (g⁻¹ • x) :=
  PA.unram_ext (f:=(φ.comp (unram ⊤ f)).toRingHom)
    (g:=(unram ⊤ f).toRingHom.comp (MulSemiringAction.toRingHom (GQp p) K₀ g⁻¹))
    (φ_unram_int hg f) x

end BT

namespace BPos

variable [FontaineBase p R] [FontaineBase p S]

def unram (f : W →+* R) : K₀ →ₐ[ℚ_[p]] BPos p R :=
  BT.pos.comp (BT.unram ⊤ f)

lemma pos_unram (f : W →+* R) (x) :
    BT.pos (BT.unram ⊤ f x) = unram f x := by rfl

lemma proj_unram (n : ℕ) (f : W →+* R) (x) :
    proj n (unram f x) = BT.unram n f x := by
  rw [← pos_unram, BT.proj_pos, BT.proj, BT.lower_unram]

lemma map_unram (g : R →+* S) (f : W →+* R) (x) :
    map p g (unram f x) = unram (g.comp f) x := by
  rw [← pos_unram, ← BT.pos_map, BT.map_unram, pos_unram]

lemma unram_of (f : W →+* R) (a : W) :
    unram f a = of (Ainf.scalar p f a) := by
  rw [← pos_unram, BT.unram_of, BT.pos_of]

end BPos

namespace BDPlus

lemma θ_unram (x) :
    θ p (BPos.unram (algebraMap W O) x) = algebraMap K₀ ℂ_[p] x := by
  refine PA.unram_ext
    (f:=(θ p).toRingHom.comp (BPos.unram (algebraMap W O)).toRingHom) (fun a => ?_) x
  change θ p (BPos.unram _ a) = _
  rw [BPos.unram_of, θ_def, BPos.theta_of, Ainf.θ_scalar, PA.fieldIso_of_of]
  rfl

lemma unram_eq (x) :
    BPos.unram (algebraMap W O) x = algebraMap K₀ (BDPlus p) x := by
  obtain ⟨e⟩ : Nonempty (Cyclo p O) := FontaineBase.cyclo
  refine DFunLike.congr_fun ((BPos.ξ_whole e).ext_sep
    (j:=IsScalarTower.toAlgHom ℚ_[p] K₀ (BDPlus p)) (fun a => ?_)) x
  rw [← ξ_def, ← θ_zero e, map_sub, θ_unram,
    IsScalarTower.toAlgHom_apply, AlgHom.map_algebraMap, sub_self]

lemma unram_of (a : W) :
    algebraMap K₀ (BDPlus p) a = BPos.of (Ainf.scalar p (algebraMap W O) a) := by
  rw [← unram_eq, BPos.unram_of]

lemma unram_pos (x) :
    algebraMap K₀ (BDPlus p) x = BT.pos (BT.unram ⊤ (algebraMap W O) x) := by
  rw [BPos.pos_unram, unram_eq]

lemma proj_unram (n : ℕ) (x) :
    BPos.proj n (algebraMap K₀ (BDPlus p) x) = BT.unram n (algebraMap W O) x := by
  rw [← unram_eq, BPos.proj_unram]

lemma lattice_unram (n) (a : W) :
    algebraMap K₀ (BDPlus p) a ∈ lattice p n := by
  rw [unram_of]; exact BPos.lattice_of _ _

end BDPlus

namespace BD

lemma unram_plus (x) :
    algebraMap K₀ (BD p) x = inc p (algebraMap K₀ (BDPlus p) x) :=
  ((inc p).map_algebraMap x).symm

lemma unram_BT (x) :
    algebraMap K₀ (BD p) x = BT.toBD p (BT.unram ⊤ (algebraMap W O) x) := by
  rw [unram_plus, BDPlus.unram_pos, BT.toBD_def]

lemma jetInt_unram (n) (a : W) :
    algebraMap K₀ (BD p) a ∈ jetInt p n := by
  rw [unram_plus, inc_mem]; exact BDPlus.lattice_unram _ _

lemma jet_unram (n : ℕ) (a : W) :
    jet n ⟨_,jetInt_unram n a⟩ =
      PD.scalar p n ⊤ (algebraMap W O) a := by
  rw [jet_def, PD.scalar_eq, ← BPos.jet_of]
  congr 1
  apply Subtype.ext
  apply inj p
  rw [inc_latticeLift]
  exact (unram_plus _).trans (congrArg (inc p) (BDPlus.unram_of _))

end BD

namespace PA

lemma iterate_unram {T : Type*} (φ : T → T) (i : K₀ → T)
    (hφ : ∀ {g : GQp p}, IsGeoFrob g p → ∀ x, φ (i x) = i (g⁻¹ • x))
    {n : ℕ} {g : GQp p} (hg : IsGeoFrob g (p ^ n)) (x) :
    φ^[n] (i x) = i (g⁻¹ • x) := by
  obtain ⟨s,hs⟩ := exists_geoFrob p
  have e (m : ℕ) : φ^[m] (i x) = i ((s^m)⁻¹ • x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hφ hs, pow_succ, mul_inv_rev, mul_smul]
  have hin := smul_unram_of_mem_inertia ((hs.pow n).inv_mul_mem_inertia hg) (g⁻¹ • x)
  rw [mul_smul, smul_inv_smul] at hin
  rw [e,hin]

end PA

lemma BT.φ_pow_unram [FontaineBase p R] {n : ℕ} {g : GQp p} (hg : IsGeoFrob g (p^n))
    (f : W →+* R) (x) :
    (BT.φ^n) (BT.unram ⊤ f x) = BT.unram ⊤ f (g⁻¹ • x) := by
  rw [AlgHom.coe_pow]
  exact PA.iterate_unram _ _ (fun h => BT.φ_unram h f) hg x

namespace BC

def unram (p : ℕ) [Fact p.Prime] : Arith.Local.unram p →ₐ[ℚ_[p]] BC p :=
  inc.comp (BT.unram ⊤ (algebraMap _ _))

lemma unram_def (x) : unram p x = inc (BT.unram ⊤ (algebraMap W O) x) := by rfl

lemma coe_unram (x) : (unram p x : BD p) = algebraMap K₀ _ x := by
  rw [unram_def, coe_inc, BD.unram_BT]

lemma unram_mem (x) : algebraMap K₀ (BD p) x ∈ BC p := by
  rw [← coe_unram]; exact (unram p x).property

lemma φ_unram {g : GQp p} (hg : IsGeoFrob g p) (x) :
    φ (unram p x) = unram p (g⁻¹ • x) := by
  rw [unram_def, φ_inc, BT.φ_unram hg, unram_def]

lemma φ_pow_unram {n : ℕ} {g : GQp p} (hg : IsGeoFrob g (p^n)) (x) :
    (φ ^ n) (unram p x) = unram p (g⁻¹ • x) := by
  rw [AlgHom.coe_pow]; exact PA.iterate_unram _ _ (fun h => φ_unram h) hg x

lemma act_unram (g : GQp p) (x) : act g (unram p x) = unram p (g • x) := by
  apply Subtype.ext
  rw [coe_act, coe_unram, coe_unram,
    IsScalarTower.algebraMap_apply K₀ (Qpbar p) (BD p), BD.act_alg,
    IsScalarTower.algebraMap_apply K₀ (Qpbar p) (BD p)]
  rfl

lemma mem_unram {x : Qpbar p} (hx : x ∈ K₀) :
    algebraMap (Qpbar p) (BD p) x ∈ BC p :=
  unram_mem (p:=p) ⟨x,hx⟩

section
variable {K : IntermediateField ℚ ℂ} {ι : qbar →+* Qpbar p}
variable (hu : localField K ι ≤ Arith.Local.unram p)

/-- The local completion embeds into BC at unramified places. -/
def scalar : localField K ι →ₐ[ℚ_[p]] BC p :=
  (unram p).comp (IntermediateField.inclusion hu)

lemma scalar_def (x) :
    scalar hu x = unram p (IntermediateField.inclusion hu x) := by rfl

lemma coe_scalar (x) :
    (scalar hu x : BD p) = algebraMap (Qpbar p) (BD p) x := by
  rw [scalar_def, coe_unram]; rfl

lemma act_scalar {g : GQp p} (hg : g ∈ localGal K ι) (x) :
    act g (scalar hu x) = scalar hu x := by
  apply Subtype.ext
  rw [coe_act, coe_scalar, BD.act_alg, (mem_localField _ _).mp x.property g hg]

lemma φ_pow_scalar [NumberField K] (x) :
    (φ ^ resDeg K ι) (scalar hu x) = scalar hu x := by
  obtain ⟨g,hg,hf⟩ := exists_geoFrobAt K ι
  rw [resCard_eq_pow] at hf
  rw [scalar_def, φ_pow_unram hf]
  exact congrArg (unram p) (Subtype.ext
    ((mem_localField _ _).mp x.property g⁻¹ ((localGal K ι).inv_mem hg)))

end
end BC

end
end OAI.NumberTheory.Transcendence.Deep
