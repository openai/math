module

public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar

/-!
# Crystalline predicates for systems, Frobenius on the complex field model

`InverseCrystalline` and `Crystalline` test membership of entries in Bcris.
The main intended use is on systems satisfying `IsDeRham`, in which
case the entries pertain to period matrices defined over BdR, and
satisf Galois covariance. We will also specialize to unramified
places to identify D_cris over the ground field.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence

noncomputable section

open Arith.Local

namespace Deep

variable (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-- Embed crystalline periods into ℂ. -/
def crEmbed : BC p →+* ℂ :=
  (pEmbed p ι).comp (BC p).val.toRingHom

lemma crEmbed_apply (x) : crEmbed p ι x = pEmbed p ι x := by rfl

lemma crEmbed_inj : Function.Injective (crEmbed p ι) :=
  (pEmbed p ι).injective.comp Subtype.val_injective

def crSubring : Subring ℂ := (crEmbed p ι).range

lemma crSubring_mem (x) : x ∈ crSubring p ι ↔ ∃ a, crEmbed p ι a = x := by rfl

lemma crSubring_iff (x : BD p) : pEmbed p ι x ∈ crSubring p ι ↔ x ∈ BC p := by
  rw [crSubring_mem]
  constructor
  · rintro ⟨a,h⟩
    rw [← (pEmbed p ι).injective (show pEmbed p ι a = pEmbed p ι x from h)]
    exact a.property
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩

lemma crSubring_rat (x : ℚ) : algebraMap ℚ ℂ x ∈ crSubring p ι := by
  rw [crSubring_mem]
  refine ⟨algebraMap ℚ_[p] _ x, ?_⟩
  rw [crEmbed_apply, Subalgebra.coe_algebraMap,map_ratCast,map_ratCast]
  rfl

variable {p}
variable (K : IntermediateField ℚ ℂ)

/-- The local-field inclusion into ℂ via BdR. -/
@[expose] def localEmb (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι →+* ℂ :=
  (pEmbed p ι).comp (algebraMap _ _)

lemma localEmb_apply (x) : localEmb K ι x = pEmbed p ι (algebraMap _ _ x) := by rfl

lemma localEmb_alg [NumberField K] (x : K) :
    localEmb K ι (toLocal K ι x) = (x : ℂ) := by
  rw [localEmb_apply,local_toBD,pEmbed_toBD]

variable {K ι}

lemma crEmbed_scalar (hu : localField K ι ≤ unram p) (x) :
    crEmbed p ι (BC.scalar hu x) = localEmb K ι x := by
  rw [crEmbed_apply,BC.coe_scalar,localEmb_apply]
  rfl

lemma crSubring_base [NumberField K] (hu : localField K ι ≤ unram p)
    (x : K) :
    algebraMap K ℂ x ∈ crSubring p ι :=
  (crSubring_mem ..).mpr ⟨BC.scalar hu (toLocal K ι x),
    (crEmbed_scalar ..).trans (localEmb_alg ..)⟩

end Deep

open Deep

namespace MumfordTate

open Groups

variable (p : Nat.Primes) (ι : qbar →+* Qpbar p)

private lemma pPhi_exists :
    ∃ e : GalC, ∀ x, e (crEmbed p ι x) = crEmbed p ι (BC.φ x) := by
  let i := (BC p).val.toRingHom
  have hi : Function.Injective i := Subtype.val_injective
  have hj : Function.Injective (i.comp BC.φ.toRingHom) := hi.comp BC.φ_injective
  have h := pEmbed_room p ι
  obtain ⟨e,he⟩ := Room.conjugate
    (h.comp (IsFractionRing.lift (K:=FractionRing (BC p)) hi))
    (h.comp (IsFractionRing.lift hj))
  refine ⟨e, fun x => ?_⟩
  have := he (algebraMap _ _ x)
  simp only [RingHom.comp_apply,IsFractionRing.lift_algebraMap] at this
  exact this

/-- Frobenius extended to the complex field model. -/
def pPhi : Phi := fun p ι => (pPhi_exists p ι).choose

lemma pPhi_cr (x) :
    pPhi p ι (crEmbed p ι x) = crEmbed p ι (BC.φ x) :=
  (pPhi_exists p ι).choose_spec x

lemma pPhi_cr_pow (r : ℕ) (x) :
    (pPhi p ι ^ r) (crEmbed p ι x) = crEmbed p ι ((BC.φ ^ r) x) := by
  induction r with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ r ih =>
    rw [pow_succ',pow_succ',AlgHom.mul_apply, ← pPhi_cr, ← ih]
    rfl

lemma pPhi_t (e : Cyclo p (integers ℂ_[p])) :
    pPhi p ι (pEmbed p ι (BD.t e)) = (p : ℕ) * pEmbed p ι (BD.t e) := by
  simpa only [BC.φ_t,map_mul,map_natCast,crEmbed_apply,BC.coe_t] using pPhi_cr p ι (BC.t e)

lemma pPhi_qp (x : ℚ_[p]) :
    pPhi p ι (pEmbed p ι (algebraMap _ _ x)) =
      pEmbed p ι (algebraMap _ _ x) := by
  simpa only [AlgHom.commutes, crEmbed_apply, Subalgebra.coe_algebraMap]
    using pPhi_cr p ι (algebraMap _ _ x)

variable (K : IntermediateField ℚ ℂ)

lemma pPhi_over_cr (x) :
    pPhi.over K p ι (crEmbed p ι x) =
      crEmbed p ι ((BC.φ ^ resDeg K ι) x) := pPhi_cr_pow ..

variable {K} [NumberField K] {ι}

lemma pPhi_over_fixed (hu : localField K ι ≤ unram p) (x) :
    pPhi.over K p ι (localEmb K ι x) = localEmb K ι x := by
  rw [← crEmbed_scalar hu, pPhi_over_cr, BC.φ_pow_scalar]

lemma pPhi_over_fixes (hu : localField K ι ≤ unram p) :
    Fixes (pPhi.over K p ι) K := by
  intro x
  change pPhi.over K p ι (x : ℂ) = (x : ℂ)
  rw [← localEmb_alg ι K x, pPhi_over_fixed p hu]

theorem pPhi_valid : pPhi.Valid := by
  intro K _
  filter_upwards [eventually_localField_le_unram K] with p hp ι
  exact pPhi_over_fixes p (hp ι)

end MumfordTate

namespace Groups.RSys

open MumfordTate Matrix

variable {K L : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable (X : Sys K n) (p : Nat.Primes) (ι : qbar →+* Qpbar p)

/-- Inverse period matrix has crystalline entries. -/
@[expose] def InverseCrystalline : Prop :=
  ∀ i j, ((X.pp p ι)⁻¹).val i j ∈ crSubring p ι

/-- Both period matrix and inverse have crystalline entries. -/
structure Crystalline : Prop where
  inverse : X.InverseCrystalline p ι
  forward : ∀ i j, (X.pp p ι).val i j ∈ crSubring p ι

lemma inverseCrystalline_base (h : K ≤ L) :
    (X.base h).InverseCrystalline p ι ↔ X.InverseCrystalline p ι := by rfl

lemma crystalline_base (h : K ≤ L) :
    (X.base h).Crystalline p ι ↔ X.Crystalline p ι :=
  ⟨fun h => ⟨h.inverse,h.forward⟩, fun h => ⟨h.inverse,h.forward⟩⟩

/-- The dR→Betti comparison matrix over crystalline periods.
Arbitrary fallback if not inverse crystalline. -/
def pci : Matrix n n (BC p) :=
  ((X.pp p ι)⁻¹).val.map (Function.invFun (crEmbed p ι))

variable {X p ι}

lemma IsDeRham.inverseCrystalline_iff (hx : X.IsDeRham) :
    X.InverseCrystalline p ι ↔
      ∀ i j, ((X.ppD p ι)⁻¹).val i j ∈ BC p := by
  simp only [InverseCrystalline, ←hx.ppD_inv_apply, crSubring_iff]

lemma IsDeRham.crystalline_iff (hx : X.IsDeRham) :
    X.Crystalline p ι ↔
      (∀ i j, ((X.ppD p ι)⁻¹).val i j ∈ BC p) ∧
      ∀ i j, (X.ppD p ι).val i j ∈ BC p := by
  rw [← hx.inverseCrystalline_iff]
  constructor
  · intro h
    refine ⟨h.inverse,fun i j => ?_⟩
    rw [← crSubring_iff p ι,hx.ppD_apply]
    exact h.forward ..
  · rintro ⟨h,g⟩
    exact ⟨h,fun i j => by rw [← hx.ppD_apply,crSubring_iff]; exact g ..⟩

namespace InverseCrystalline

lemma pci_emb_apply (h : X.InverseCrystalline p ι) (i j) :
    crEmbed p ι (X.pci p ι i j) = ((X.pp p ι)⁻¹).val i j :=
  Function.invFun_eq ((crSubring_mem ..).mp (h i j))

lemma pci_emb (h : X.InverseCrystalline p ι) :
    (X.pci p ι).map (crEmbed p ι) = ((X.pp p ι)⁻¹).val := by
  ext; exact h.pci_emb_apply ..

lemma pci_val (h : X.InverseCrystalline p ι) (hx : X.IsDeRham) :
    (X.pci p ι).map (BC p).val = ((X.ppD p ι)⁻¹).val := by
  apply Matrix.map_injective (pEmbed p ι).injective
  exact h.pci_emb.trans (hx.ppD_inv p ι).symm

lemma φpci_emb (h : X.InverseCrystalline p ι) :
    ((X.pci p ι).map (BC.φ ^ resDeg K ι)).map (crEmbed p ι) =
      (twist (pPhi.over K p ι) (X.pp p ι)⁻¹).val := by
  ext i j
  rw [Matrix.map_apply,Matrix.map_apply, ← pPhi_over_cr, h.pci_emb_apply]
  rfl

end InverseCrystalline

variable (X p ι)

/-- Matrix over BdR corresponding to `cr pPhi` under inverse crystalline
and de Rham conditions. -/
def crD : Matrix n n (BD p) :=
  (X.ppD p ι).val * (((X.pci p ι).map (BC.φ ^ resDeg K ι)).map (BC p).val)

lemma crD_def : X.crD p ι =
    (X.ppD p ι).val * (((X.pci p ι).map (BC.φ ^ resDeg K ι)).map (BC p).val) := by rfl

variable {X p ι}

namespace InverseCrystalline

lemma crD_emb (h : X.InverseCrystalline p ι) (hx : X.IsDeRham) :
    (X.crD p ι).map (pEmbed p ι) = (X.cr pPhi p ι).val := by
  rw [crD_def,Matrix.map_mul,hx.ppD_val,cr,Units.val_mul]
  exact congrArg ((X.pp p ι).val * ·) h.φpci_emb

lemma cr_eq_iff (h : X.InverseCrystalline p ι) (A : Matrix n n (BC p)) :
    (X.cr pPhi p ι).val = A.map (crEmbed p ι) ↔
      (X.pci p ι).map (BC.φ ^ resDeg K ι) = X.pci p ι * A := by
  rw [← (Matrix.map_injective (crEmbed_inj p ι)).eq_iff]
  rw [h.φpci_emb,Matrix.map_mul,h.pci_emb,cr,Units.val_mul]
  constructor
  · intro e
    rw [← e,← mul_assoc,Units.inv_mul,one_mul]
  · intro e
    rw [e,← mul_assoc,Units.mul_inv,one_mul]

end InverseCrystalline

/-- Produce inverse crystalline and identify Frobenius with a candidate
from a model. -/
lemma IsDeRham.cr_eq (hx : X.IsDeRham) (P A : Matrix n n (BC p))
    (hp : P.map (BC p).val = ((X.ppD p ι)⁻¹).val)
    (ha : P.map (BC.φ ^ resDeg K ι) = P * A) :
    X.InverseCrystalline p ι ∧ (X.cr pPhi p ι).val = A.map (crEmbed p ι) := by
  have h : X.InverseCrystalline p ι :=
    hx.inverseCrystalline_iff.mpr (fun i j => by rw [← hp]; exact (P i j).property)
  have e : X.pci p ι = P :=
    Matrix.map_injective (f:=(BC p).val) Subtype.val_injective
      ((h.pci_val hx).trans hp.symm)
  exact ⟨h,(h.cr_eq_iff _).mpr (by rwa [e])⟩

end Groups.RSys

end
end OAI.NumberTheory.Transcendence
