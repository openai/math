module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Base

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Arith.Local Deep MumfordTate Matrix

noncomputable section

variable {K L : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : Sys K n) (p : Nat.Primes) (ι : qbar →+* Qpbar p)

/-- Lift of the p-adic period matrix (arbitrary fallback). -/
def ppD : GL n (BD p) :=
  Function.invFun (GeneralLinearGroup.map (pEmbed p ι)) (X.pp p ι)

lemma ppD_eq {P : GL n (BD p)}
    (h : GeneralLinearGroup.map (pEmbed p ι) P = X.pp p ι) :
    X.ppD p ι = P := by
  rw [ppD,← h]
  apply Function.leftInverse_invFun
  exact Units.map_injective (Matrix.map_injective (pEmbed p ι).injective)

@[simp]
lemma base_ppD (h : K ≤ L) : (X.base h).ppD p ι = X.ppD p ι := rfl

/-- Test filtered compatibility of a period matrix.

Column half: inverse takes filtered de Rham vectors to filtered
Betti vectors. Row half: same on duals. The de Rham vectors
for testing are over Qpbar; filtered means they map into the Hodge
filtration via the specified embedding into ℂ.
-/
structure FilteredPeriod (P : GL n (BD p)) : Prop where
  col (i : ℤ) (v : n → Qpbar p)
    (hv : pEmbedAlg p ι ∘ v ∈ X.FdR RI.hod i) (a : n) :
    ((P⁻¹).val *ᵥ (algebraMap (Qpbar p) _ ∘ v)) a ∈ BD.fil p i
  row (i : ℤ) (v : n → Qpbar p)
    (hv : ∀ w ∈ X.FdR RI.hod (1-i), (pEmbedAlg p ι ∘ v) ⬝ᵥ w = 0) (a : n) :
    ((algebraMap (Qpbar p) _ ∘ v) ᵥ* P.val) a ∈ BD.fil p i

/-- All p-adic periods defined over BD, compatibly with the
étale and Hodge structures in the system. -/
structure IsDeRham : Prop where
  etale : X.Etale
  mhs : X.IsMHS RI.hod
  map_ppD (p : Nat.Primes) (ι) :
    GeneralLinearGroup.map (pEmbed p ι) (X.ppD p ι) = X.pp p ι
  filtered (p : Nat.Primes) (ι) :
    X.FilteredPeriod p ι (X.ppD p ι)
  pre (p : Nat.Primes) (ι) (σ : GK K) :
    X.ppD p (ι.comp σ.val.toRingHom) =
      X.ppD p ι * GeneralLinearGroup.map (algebraMap ℚ_[p] _) (X.rhoAdic p σ)
  post (p : Nat.Primes) (ι) (g : GQp p) :
    X.ppD p (g.toRingHom.comp ι) =
      GeneralLinearGroup.map (BD.act g).toRingHom (X.ppD p ι)

variable {X p ι}

lemma FilteredPeriod.base {P} (h : X.FilteredPeriod p ι P) (hKL : K ≤ L) :
    (X.base hKL).FilteredPeriod p ι P :=
  ⟨h.col, h.row⟩

namespace IsDeRham

lemma mk' (et : X.Etale) (mhs : X.IsMHS RI.hod)
    (P : (p : Nat.Primes) → (qbar →+* Qpbar p) → GL n (BD p))
    (map : ∀ (p : Nat.Primes) (ι : qbar →+* Qpbar p), GeneralLinearGroup.map (pEmbed p ι) (P p ι) = X.pp p ι)
    (filtered : ∀ (p : Nat.Primes) (ι : qbar →+* Qpbar p), X.FilteredPeriod p ι (P p ι))
    (pre : ∀ (p : Nat.Primes) (ι : qbar →+* Qpbar p) (σ : GK K), P p (ι.comp σ.val.toRingHom) =
      P p ι * GeneralLinearGroup.map (algebraMap ℚ_[p] _) (X.rhoAdic p σ))
    (post : ∀ (p : Nat.Primes) (ι : qbar →+* Qpbar p) (g : GQp p), P p (g.toRingHom.comp ι) =
      GeneralLinearGroup.map (BD.act g).toRingHom (P p ι)) :
    X.IsDeRham := by
  obtain rfl : X.ppD = P := funext fun p => funext fun ι => X.ppD_eq _ _ (map p ι)
  exact ⟨et,mhs,map,filtered,pre,post⟩

lemma base (h : X.IsDeRham) (hKL : K ≤ L) : (X.base hKL).IsDeRham where
  etale := h.etale.base hKL
  mhs := h.mhs.base hKL
  map_ppD := h.map_ppD
  filtered p ι := (h.filtered p ι).base hKL
  pre p ι σ := h.pre p ι (Subgroup.inclusion (GK_antitone hKL) σ)
  post := h.post

lemma equivariant (h : X.IsDeRham) (p : Nat.Primes) (ι) (g : localGal K ι) :
    GeneralLinearGroup.map (BD.act (g : GQp p)).toRingHom (X.ppD p ι) =
      X.ppD p ι * GeneralLinearGroup.map (algebraMap ℚ_[p] _)
        (X.rhoAdic p (resK K ι g)) := by
  rw [← h.post,← h.pre, coe_resK, comp_resQ]

lemma ppD_val (h : X.IsDeRham) (p : Nat.Primes) (ι) :
    (X.ppD p ι).val.map (pEmbed p ι) = (X.pp p ι).val :=
  congrArg Units.val (h.map_ppD p ι)

lemma ppD_inv (h : X.IsDeRham) (p : Nat.Primes) (ι) :
    ((X.ppD p ι)⁻¹).val.map (pEmbed p ι) = ((X.pp p ι)⁻¹).val :=
  congrArg (fun x => (x⁻¹).val) (h.map_ppD p ι)

lemma ppD_apply (h : X.IsDeRham) (p : Nat.Primes) (ι a b) :
    pEmbed p ι ((X.ppD p ι).val a b) = (X.pp p ι).val a b :=
  congrArg (fun M => M a b) (h.ppD_val p ι)

lemma ppD_inv_apply (h : X.IsDeRham) (p : Nat.Primes) (ι a b) :
    pEmbed p ι (((X.ppD p ι)⁻¹).val a b) = ((X.pp p ι)⁻¹).val a b :=
  congrArg (fun M => M a b) (h.ppD_inv p ι)

end IsDeRham

lemma IsHom.ppD_comm {Y : Sys K m} [NumberField K] {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hx : X.IsDeRham) (hy : Y.IsDeRham)
    {B : Matrix m n ℚ} (hb : B.map (algebraMap ℚ ℂ) = f)
    {D : Matrix m n K} (hd : D.map (algebraMap K ℂ) = X.dR Y f)
    (p : Nat.Primes) (ι) :
    D.map (toBD K ι) * (X.ppD p ι).val =
      (Y.ppD p ι).val * B.map (algebraMap ℚ (BD p)) := by
  apply Matrix.map_injective (pEmbed p ι).injective
  have d : pEmbed p ι ∘ toBD K ι = algebraMap K ℂ :=
    funext (pEmbed_toBD K ι)
  have b : pEmbed p ι ∘ algebraMap ℚ (BD p) = algebraMap ℚ ℂ :=
    funext (map_ratCast (pEmbed p ι))
  beta_reduce
  rw [Matrix.map_mul,Matrix.map_mul,hx.ppD_val,hy.ppD_val,
    Matrix.map_map,d,hd,Matrix.map_map,b,hb,hf.pp_comm]

namespace FilteredPeriod

variable {P : GL n (BD p)}

lemma col_K [NumberField K] (h : X.FilteredPeriod p ι P)
    (i : ℤ) (v : n → K)
    (hv : algebraMap K ℂ ∘ v ∈ X.FdR RI.hod i) (a : n) :
    ((P⁻¹).val *ᵥ (toBD K ι ∘ v)) a ∈ BD.fil p i := by
  have e : pEmbedAlg p ι ∘ (emb K ι ∘ v) = algebraMap K ℂ ∘ v :=
    funext fun a => pEmbedAlg_emb K ι (v a)
  exact h.col i (emb K ι ∘ v) (e ▸ hv) a

lemma row_K [NumberField K] (h : X.FilteredPeriod p ι P)
    (i : ℤ) (v : n → K)
    (hv : ∀ w ∈ X.FdR RI.hod (1-i), (algebraMap K ℂ ∘ v) ⬝ᵥ w = 0) (a : n) :
    ((toBD K ι ∘ v) ᵥ* P.val) a ∈ BD.fil p i := by
  have e : pEmbedAlg p ι ∘ (emb K ι ∘ v) = algebraMap K ℂ ∘ v :=
    funext fun a => pEmbedAlg_emb K ι (v a)
  exact h.row i (emb K ι ∘ v) (e ▸ hv) a

omit [Fintype n] in
private lemma map_single {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a : n) :
    f ∘ Pi.single a 1 = Pi.single a 1 := by
  ext b
  simp only [Function.comp_apply,Pi.single_apply]
  split <;> simp

lemma col_mem (h : X.FilteredPeriod p ι P)
    (i : ℤ) (a b : n)
    (hb : Pi.single b 1 ∈ X.FdR RI.hod i) :
    (P⁻¹).val a b ∈ BD.fil p i := by
  have := h.col i (Pi.single b 1) (by rwa [map_single]) a
  rwa [map_single,mulVec_single_one] at this

lemma row_mem (h : X.FilteredPeriod p ι P)
    (i : ℤ) (a b : n)
    (ha : ∀ w ∈ X.FdR RI.hod (1-i), w a = 0) :
    P.val a b ∈ BD.fil p i := by
  have := h.row i (Pi.single a 1) (by rw [map_single]; simpa) b
  rwa [map_single,single_one_vecMul] at this

end FilteredPeriod

variable (X p ι)

/-- The filtration induced from the de Rham side, in Betti
coordinates using a period matrix. -/
def deepFil (P : GL n (BD p)) (i : ℤ) :
    Submodule (BDPlus p) (n → BD p) :=
  Submodule.span _ {y | ∃ (j : ℤ) (v : n → Qpbar p),
    pEmbedAlg p ι ∘ v ∈ X.FdR RI.hod j ∧
    ∃ c ∈ BD.fil p (i-j),
      y = c • ((P⁻¹).val *ᵥ (algebraMap (Qpbar p) _ ∘ v))}

variable {X p ι} {P : GL n (BD p)}

lemma deepFil_mem (P : GL n (BD p)) {i j : ℤ} {v : n → Qpbar p}
    (hv : pEmbedAlg p ι ∘ v ∈ X.FdR RI.hod j) {c} (hc : c ∈ BD.fil p (i-j)) :
    c • ((P⁻¹).val *ᵥ (algebraMap (Qpbar p) _ ∘ v)) ∈ X.deepFil p ι P i :=
  Submodule.subset_span ⟨j,v,hv,c,hc,rfl⟩

lemma deepFil_pair (k : ℤ) (w : n → Qpbar p)
    (hw : ∀ v ∈ X.FdR RI.hod (1-k), (pEmbedAlg p ι ∘ w) ⬝ᵥ v = 0)
    {i : ℤ} {y} (hy : y ∈ X.deepFil p ι P i) :
    (algebraMap (Qpbar p) _ ∘ w) ᵥ* P.val ⬝ᵥ y ∈ BD.fil p (i+k) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,v,hv,c,hc,rfl⟩ := hy
    rw [dotProduct_smul,dotProduct_mulVec,vecMul_vecMul,Units.mul_inv,vecMul_one,
      ← RingHom.map_dotProduct,smul_eq_mul,show i+k = (i-j)+(j+k) by omega]
    apply BD.mul_fil hc
    rw [BD.alg_fil]
    rcases le_or_gt (j+k) 0 with h|h
    · exact Or.inl h
    right
    apply (pEmbedAlg p ι).injective
    rw [map_zero,RingHom.map_dotProduct]
    exact hw _ (X.anti_FdR RI.hod (show 1-k ≤ j by omega) hv)
  | zero => rw [dotProduct_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [dotProduct_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [dotProduct_smul]; exact Submodule.smul_mem _ _ ha

lemma FilteredPeriod.deepFil_le (h : X.FilteredPeriod p ι P)
    {i : ℤ} {y} (hy : y ∈ X.deepFil p ι P i) (a : n) : y a ∈ BD.fil p i := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,v,hv,c,hc,rfl⟩ := hy
    rw [Pi.smul_apply,smul_eq_mul]
    simpa only [sub_add_cancel] using BD.mul_fil hc (h.col _ _ hv a)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha

lemma FilteredPeriod.mk_span
    (col : ∀ (i : ℤ) (v : n → Qpbar p),
      pEmbedAlg p ι ∘ v ∈ X.FdR RI.hod i → ∀ a,
      ((P⁻¹).val *ᵥ (algebraMap (Qpbar p) _ ∘ v)) a ∈ BD.fil p i)
    (span : ∀ a, Pi.single a 1 ∈ X.deepFil p ι P 0) :
    X.FilteredPeriod p ι P where
  col := col
  row i w hw a := by
    have := deepFil_pair i w hw (span a)
    simpa using this

lemma FilteredPeriod.of_deepFil
    (eq : ∀ y, y ∈ X.deepFil p ι P 0 ↔ ∀ a, y a ∈ BD.fil p 0) :
    X.FilteredPeriod p ι P := by
  apply mk_span
  · intro i v hv a
    have h := (eq _).mp (deepFil_mem P hv (BD.zpow_fil (BD.std_param p) (0-i))) a
    refine (BD.shift_fil (BD.std_param p) (0-i) _ _).mp ?_
    rw [sub_add_cancel]
    exact h
  · intro a
    rw [eq]
    intro b
    rw [Pi.single_apply]
    split
    · exact (BD.fil_zero _).mpr ⟨1,map_one _⟩
    · exact Submodule.zero_mem _

/-- Checking generation on any BDPlus-spanning set of positive vectors. -/
lemma deepFil_span
    (S : Set (n → BDPlus p)) (hS : Submodule.span (BDPlus p) S = ⊤)
    (h : ∀ y ∈ S, BD.inc p ∘ y ∈ X.deepFil p ι P 0) (a) :
    Pi.single a 1 ∈ X.deepFil p ι P 0 := by
  let f : (n → BDPlus p) →ₗ[BDPlus p] (n → BD p) :=
    { toFun := fun y => BD.inc p ∘ y
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun c y => funext fun b => by
        change BD.inc p (c * y b) = c • BD.inc p (y b)
        rw [map_mul, Algebra.smul_def, BD.inc_apply] }
  have hf : ⊤ ≤ (X.deepFil p ι P 0).comap f := by
    rw [← hS]
    exact Submodule.span_le.mpr h
  have e : f (Pi.single a 1) = Pi.single a 1 :=
    FilteredPeriod.map_single (BD.inc p).toRingHom a
  rw [← e]
  exact Submodule.mem_comap.mp (hf Submodule.mem_top)

/-- Membership via divided vectors. -/
lemma deepFil_div {r : BDPlus p} (hr : BD.Parameter r) {y : n → BD p}
    (j : ℤ) {v : n → Qpbar p} (hv : pEmbedAlg p ι ∘ v ∈ X.FdR RI.hod j)
    (e : (BD.inc p r ^ j) • y = (P⁻¹).val *ᵥ (algebraMap (Qpbar p) _ ∘ v)) :
    y ∈ X.deepFil p ι P 0 := by
  have := deepFil_mem P hv (BD.zpow_fil hr (0-j))
  rwa [← e, smul_smul, ← zpow_add₀ (BD.parameter_ne hr), sub_add_cancel,
    zpow_zero, one_smul] at this

end

end OAI.NumberTheory.Transcendence.Groups.RSys
