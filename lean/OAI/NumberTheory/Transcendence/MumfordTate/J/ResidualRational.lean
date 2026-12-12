module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Rational points and twisted coordinates

Auxiliaries in prime characteristic for the residual image proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Residual

open Groups Matrix Set

variable {K : Type} [Field K]

/-- The prime-field grid. -/
def Grid (p : ℕ) (ι : Type) : Set (ι → K) := {x | ∀ i, x i ^ p = x i}

def locus (p : ℕ) {ι : Type} (X : Set (ι → K)) := X ∩ Grid p ι

section

variable (p : ℕ) [Fact p.Prime] [CharP K p]

abbrev castFp : ZMod p →+* K := ZMod.castHom (dvd_refl p) K

theorem mem_range_castFp {x : K} : x ∈ range (castFp p) ↔ x^p = x := by
  rw [← Subfield.mem_bot_iff_pow_eq_self K p, ← ZMod.fieldRange_castHom_eq_bot p]
  exact Iff.rfl

theorem Grid_eq (ι : Type) :
    Grid (K := K) p ι = range (fun x : ι → ZMod p => castFp p ∘ x) := by
  ext y
  constructor
  · intro h
    choose x hx using (fun i => (mem_range_castFp p).mpr (h i))
    exact ⟨x, funext hx⟩
  · rintro ⟨x,rfl⟩ i
    exact (mem_range_castFp p).mp ⟨x i,rfl⟩

theorem finite_Grid (ι : Type) [Finite ι] : (Grid (K := K) p ι).Finite :=
  by rw [Grid_eq]; exact finite_range _

theorem finite_locus {ι : Type} [Finite ι] (X : Set (ι → K)) : (locus p X).Finite :=
  (finite_Grid p ι).subset inter_subset_right

theorem ncard_Grid (ι : Type) [Fintype ι] :
    (Grid (K := K) p ι).ncard = p^(Fintype.card ι) := by
  classical
  rw [Grid_eq, ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  intro x y h
  exact funext fun i => (castFp (K := K) p).injective (congrFun h i)


open MvPolynomial

theorem zeros {ι : Type} [Fintype ι] {P : MvPolynomial ι K} (h : P ≠ 0) :
    (locus p {x | eval x P = 0}).ncard * p ≤ P.totalDegree * p^(Fintype.card ι) := by
  classical
  let e := Fintype.equivFin ι
  let S : Finset K := Finset.univ.map ⟨castFp p, (castFp p).injective⟩
  have hs : S.card = p := by simp [S, ZMod.card]
  have hmem (x : K) (hx : x^p = x) : x ∈ S := by
    obtain ⟨y,rfl⟩ := (mem_range_castFp p).mpr hx
    exact Finset.mem_map.mpr ⟨y,Finset.mem_univ _,rfl⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hb := schwartz_zippel_totalDegree
    ((map_ne_zero_iff _ (rename_injective e e.injective)).mpr h) S
  rw [hs, div_le_div_iff₀ (by positivity) (by positivity), ← Nat.cast_pow, ← Nat.cast_mul,
    ← Nat.cast_mul, Nat.cast_le] at hb
  refine le_trans ?_ (hb.trans (Nat.mul_le_mul_right _ (totalDegree_rename_le e P)))
  apply Nat.mul_le_mul_right
  rw [← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn (fun x => x ∘ e.symm) ?_
    (Function.Surjective.injective_comp_right e.symm.surjective).injOn
  rintro x ⟨hx,hx'⟩
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hmem _ (hx' _)), ?_⟩
  rw [eval_rename, Function.comp_assoc, e.symm_comp_self]
  exact hx


theorem principal_many {ι : Type} [Fintype ι] {P : MvPolynomial ι K} (h : P ≠ 0)
    (hd : 10 * P.totalDegree ≤ p) :
    9 * p^(Fintype.card ι) ≤ 10 * (locus p {x | eval x P ≠ 0}).ncard := by
  let Z := locus p {x | eval x P = 0}
  have hs : Z ⊆ Grid p ι := inter_subset_right
  have he : Grid p ι \ Z = locus p {x | eval x P ≠ 0} := by
    ext; simp [Z, locus]; tauto
  have hc := ncard_sdiff_add_ncard_of_subset hs (finite_Grid p ι)
  rw [he, ncard_Grid] at hc
  have hb : 10 * Z.ncard ≤ p ^ (Fintype.card ι) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Fact.out : p.Prime).pos
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (zeros p h)).trans ?_
    rw [← mul_assoc, mul_comm]
    exact Nat.mul_le_mul_left _ hd
  omega


/-- A change of coordinates on a restriction of scalars, for passing
from ordinary grid points to Frobenius-tuples. -/
def Twists {b : ℕ} (p : ℕ) (T : GL (Fin b) K) :=
  ∀ x ∈ Grid p (Fin b), ∃ s : K, s^(p^b) = s ∧ ∀ i : Fin b, (T.val *ᵥ x) i = s ^ p ^ i.val

theorem exists_twist [IsAlgClosed K] {b : ℕ} (hb : 0 < b) (hp : 3 ≤ p) :
    ∃ T : GL (Fin b) K, Twists p T := by
  let σ := iterateFrobenius K p
  have hp1 : 1 < p := by omega
  have hpb : 0 < p^b := by positivity
  have : NeZero ((p^b - 1 : ℕ) : K) := by
    constructor
    rw [Nat.cast_sub hpb, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow hb.ne', Nat.cast_one]
    simp
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p^b-1)
  have small (i : Fin b) : p ^ i.val < p ^ b - 1 := by
    have h1 : 0 < p^i.val := by positivity
    have h2 : p^i.val * 3 ≤ p^b :=
      (Nat.mul_le_mul_left _ hp).trans (by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hp1.le i.isLt)
    omega
  have fixed : σ b ζ = ζ := by
    rw [iterateFrobenius_def, ← Nat.sub_add_cancel hpb, pow_succ, hζ.pow_eq_one, one_mul]

  let M := vandermonde (fun i : Fin b => σ i.val ζ)
  have hm : M.det ≠ 0 := by
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j h
    apply Fin.ext
    exact (pow_right_strictMono₀ hp1).injective (hζ.pow_inj (small _) (small _) h)
  refine ⟨GeneralLinearGroup.mk' M (invertibleOfNonzero hm), ?_⟩
  intro x hx
  have hx' (i : Fin b) (j) : σ j (x i) = x i := by
    rw [iterateFrobenius_def]
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, hx]
  let s : K := ∑ i : Fin b, ζ ^ i.val * x i
  have h (j) : s ^ p ^ j = ∑ i : Fin b, σ j ζ ^ i.val * x i := by
    rw [← iterateFrobenius_def]
    simp only [s, map_sum, map_mul, map_pow, hx', ← show σ = iterateFrobenius K p from rfl]
  refine ⟨s, by rw [h, fixed], fun i => (h i.val).symm⟩


/-! ### The Frobenius-fixed part -/

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev fr : GL n K →* GL n K :=
  GeneralLinearGroup.map (frobenius _ p)

def fixed : Subgroup (GL n K) :=
  (fr p).eqLocus (MonoidHom.id _)

theorem mem_fixed {x : GL n K} : x ∈ fixed p ↔ fr p x = x := Iff.rfl

theorem grid_entries {x : GL n K} (h : x ∈ fixed p) :
    glEntries x ∈ Grid p (Bool × n × n) := by
  intro i
  simpa [fr, glEntries_map, frobenius_def] using congrArg (fun y => glEntries y i) ((mem_fixed p).mp h)

omit [CharP K p] in
theorem entries_inj : Function.Injective (glEntries (n := n) (R := K)) := by
  intro x y h
  apply Units.ext
  exact Matrix.ext fun i j => congrFun h (false,i,j)

theorem finite_fixed : (fixed (n := n) (K := K) p : Set (GL n K)).Finite := by
  refine ((finite_Grid p _).subset ?_).of_finite_image entries_inj.injOn
  exact image_subset_iff.mpr (fun _ => grid_entries p)


variable (G : Model n)

/-- Rational points of the model (when a group). -/
def rp : Subgroup (GL n K) := G.group K ⊓ fixed p

theorem finite_rp : (rp (K := K) p G : Set (GL n K)).Finite :=
  (finite_fixed p).subset (fun _ hx => hx.2)

variable {G}

theorem mem_rp (h : G.IsGroup K) {x} : x ∈ rp p G ↔ x ∈ G.pts K ∧ fr p x = x :=
  and_congr h.mem Iff.rfl

theorem ncard_rp_le (h : G.IsGroup K) :
    (rp (K := K) p G : Set (GL n K)).ncard ≤ (locus p (glEntries '' G.pts K)).ncard :=
  ncard_le_ncard_of_injOn glEntries
    (fun x hx => ⟨⟨x,h.mem.mp hx.1,rfl⟩, grid_entries p hx.2⟩)
    entries_inj.injOn (finite_locus p _)

variable {c : Cover G}

/-- Restriction of q to rational points. -/
def projHom (h : c.IsHom K) : rp (K := K) p c.H →* GL n K where
  toFun y := c.q y.val
  map_one' := h.q_one
  map_mul' y z := h.q_mul (h.source.mem.mp y.prop.1) (h.source.mem.mp z.prop.1)

theorem mem_projHom_range (h : c.IsHom K) {x} :
    x ∈ (projHom p h).range ↔ ∃ y ∈ c.H.pts K, fr p y = y ∧ c.q y = x := by
  simp [projHom, mem_rp p h.source, and_assoc]


/-- The Frobenius discrepancy of a lift lies in the kernel. -/
theorem fr_lift (h : c.IsHom K) {y} (hy : y ∈ c.H.pts K)
    (hf : fr p (c.q y) = c.q y) :
    ∃ z ∈ c.Z K, fr p y = y * z := by
  have h₁ := h.source.inv_mem hy
  have h₂ : fr p y ∈ c.H.pts K := c.H.map_mem _ hy
  refine ⟨_, ⟨h.source.mul_mem h₁ h₂, ?_⟩, (mul_inv_cancel_left y _).symm⟩
  have hm : c.q (fr p y) = fr p (c.q y) := h.q_map _ hy
  rw [h.q_mul h₁ h₂, h.q_inv hy, hm, hf, inv_mul_cancel]

/-- Conjugation by a lift preserves rationality. -/
theorem lift_conj (h : c.Isogeny K) {x} (hx : x ∈ c.H.pts K)
    (hf : fr p (c.q x) = c.q x) {y} (hy : y ∈ rp (K := K) p c.H) :
    x * y * x⁻¹ ∈ rp p c.H := by
  rw [mem_rp p h.source] at hy ⊢
  refine ⟨h.source.mul_mem (h.source.mul_mem hx hy.1) (h.source.inv_mem hx), ?_⟩
  obtain ⟨z,hz,hz'⟩ := fr_lift p h.toIsHom hx hf
  rw [map_mul, map_mul, map_inv, hz', hy.2, mul_assoc x z y,
    (h.central hz hy.1).eq]
  simp [mul_assoc]


omit [CharP K p] in
theorem q_pow (h : c.IsHom K) {x} (hx : x ∈ c.H.pts K) (m : ℕ) :
    c.q (x ^ m) = c.q x ^ m :=
  congrArg Subtype.val (map_pow h.hom (⟨x, h.source.mem.mpr hx⟩ : c.H.group K) m)

omit [CharP K p] in
theorem kernel_pow (h : c.IsHom K) {z} (hz : z ∈ c.Z K) :
    z ^ (c.Z K).ncard = 1 := by
  let S : Subgroup (GL (Fin c.m) K) := {
    carrier := c.Z K
    one_mem' := ⟨h.source.one_mem, h.q_one⟩
    mul_mem' := fun {x y} hx hy => ⟨h.source.mul_mem hx.1 hy.1,
      by rw [h.q_mul hx.1 hy.1, hx.2, hy.2, one_mul]⟩
    inv_mem' := fun {x} hx => ⟨h.source.inv_mem hx.1, by rw [h.q_inv hx.1, hx.2, inv_one]⟩ }
  rw [← Nat.card_coe_set_eq]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hz⟩ : S)))

theorem pow_mem_projHom_range (h : c.Isogeny K) {x} (hx : x ∈ rp (K := K) p G) :
    x ^ (c.Z K).ncard ∈ (projHom p h.toIsHom).range := by
  rw [mem_rp p h.target] at hx
  obtain ⟨y,hy,rfl⟩ := h.surj hx.1
  obtain ⟨z,hz,hz'⟩ := fr_lift p h.toIsHom hy hx.2

  rw [mem_projHom_range]
  refine ⟨y ^ (c.Z K).ncard, h.source.mem.mp (pow_mem (c.H.pts_subset hy) _), ?_,
    q_pow h.toIsHom hy _⟩
  rw [map_pow, hz', (h.central hz hy).symm.mul_pow, kernel_pow h.toIsHom hz, mul_one]

theorem primary_mem_projHom_range (h : c.Isogeny K) (hz : (c.Z K).ncard < p)
    {x} (hx : x ∈ rp (K := K) p G) {m : ℕ} (hxm : x^(p^m) = 1) :
    x ∈ (projHom p h.toIsHom).range := by
  have hz0 : 0 < (c.Z K).ncard := (ncard_pos h.finite).mpr ⟨1, h.source.one_mem, h.q_one⟩
  have hp : p.Prime := Fact.out
  obtain ⟨u,v,e⟩ := ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz0 hz)).pow_left m).isCoprime
  have he : (x ^ (c.Z K).ncard) ^ v = x := by
    have h : x ^ (1 : ℤ) = x := zpow_one x
    rwa [← e, zpow_add, zpow_mul', zpow_mul', zpow_natCast, zpow_natCast, hxm, one_zpow,
      one_mul] at h
  exact he ▸ (projHom p h.toIsHom).range.zpow_mem (pow_mem_projHom_range p h hx) v

end


/-! ### Incidence count -/

variable {A B : Type} {X : Set A}

def incidence (X : Set A) (f : A → B) : Set (A × A) :=
  {z | z.1 ∈ X ∧ z.2 ∈ X ∧ f z.1 = f z.2}


theorem incidence_bound (hx : X.Finite) (f : A → B) :
    X.ncard ^ 2 ≤ (f '' X).ncard * (incidence X f).ncard := by
  classical
  have hz : (incidence X f).Finite := (hx.prod hx).subset (fun _ h => ⟨h.1,h.2.1⟩)
  have hy := hx.image f
  have hf : MapsTo f hx.toFinset hy.toFinset := by simp; exact mapsTo_image ..
  have hg : MapsTo (fun z : A × A => f z.1) hz.toFinset hy.toFinset := by
    simp only [Finite.coe_toFinset]
    exact fun z h => ⟨_, h.1, rfl⟩
  rw [ncard_eq_toFinset_card _ hx, ncard_eq_toFinset_card _ hy, ncard_eq_toFinset_card _ hz,
    Finset.card_eq_sum_card_fiberwise hf, Finset.card_eq_sum_card_fiberwise hg]
  let s (b : B) := {a ∈ hx.toFinset | f a = b}
  have he (b : B) : {z ∈ hz.toFinset | f z.1 = b} = (s b) ×ˢ (s b) := by
    ext z
    simp only [s, Finset.mem_filter, Finite.mem_toFinset, incidence, Set.mem_ofPred_eq,
      Finset.mem_product]
    grind
  simp_rw [he, Finset.card_product, ← sq]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq hy.toFinset (fun _ => 1) (fun b => (s b).card)


theorem exists_div_of_large [Group B] (H : Subgroup B) (hH : (H : Set B).Finite)
    {Y : Set B} (hs : Y ⊆ H) (hc : (H : Set B).ncard < 2 * Y.ncard) {x} (hx : x ∈ H) :
    ∃ u ∈ Y, ∃ v ∈ Y, x = u * v⁻¹ := by
  have hy := hH.subset hs
  let Z := (x * ·) '' Y
  have hz : Z ⊆ H := image_subset_iff.mpr (fun _ hu => H.mul_mem hx (hs hu))
  have hz' : Z.ncard = Y.ncard := ncard_image_of_injective Y (mul_right_injective x)
  have hi : ¬Disjoint Y Z := by
    intro hd
    have h := ncard_le_ncard (union_subset hs hz) hH
    rw [ncard_union_eq hd hy (hH.subset hz), hz', ← two_mul] at h
    exact hc.not_ge h
  obtain ⟨u,hu,v,hv,rfl⟩ := not_disjoint_iff.mp hi
  exact ⟨_, hu, v, hv, (mul_inv_cancel_right x v).symm⟩


private theorem arithmetic {x y z h P Q R : ℕ} (hp : 0 < P) (he : Q * R = P^2)
    (hxy : x^2 ≤ y * z) (hx : 9 * P ≤ 10 * x)
    (hz : 100 * z ≤ 101 * Q) (hh : 100 * h ≤ 101 * R) : h < 2 * y := by
  by_contra! hle
  apply (show (101*101) * P^2 < 2*100*(9*P)^2 by
    rw [mul_pow, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)).not_ge
  calc
    _ ≤ 2*100*(10*x)^2 := by gcongr
    _ ≤ 2*100*(10^2*(y*z)) := by rw [mul_pow]; gcongr
    _ = (100 * (2 * y)) * (100 * z) := by ring
    _ ≤ (101 * R) * (101 * Q) :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ hle).trans hh) hz
    _ = _ := by rw [← he]; ring

theorem exists_div_of_incidence [Group B] (H : Subgroup B) (hH : (H : Set B).Finite)
    {p m d e : ℕ} (hp : 0 < p) (he : e + d = 2 * m) (hx : X.Finite)
    (f : A → B) (hf : MapsTo f X H)
    (hm : 9 * p^m ≤ 10 * X.ncard)
    (hz : 100 * (incidence X f).ncard ≤ 101 * p^e)
    (hd : 100 * (H : Set B).ncard ≤ 101 * p^d)
    {x} (hx' : x ∈ H) : ∃ u ∈ X, ∃ v ∈ X, x = f u * (f v)⁻¹ := by

  have h := arithmetic (pow_pos hp m) (by rw [← pow_add, he, pow_mul'])
    (incidence_bound hx f) hm hz hd
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ :=
    exists_div_of_large H hH hf.image_subset h hx'
  exact ⟨u,hu,v,hv,rfl⟩


variable {ι : Type}

def plane (v : Bool × ι → K) (b : Bool) : ι → K := fun i => v (b,i)

def double (U : Set (ι → K)) (f : (ι → K) → B) : Set (Bool × ι → K) :=
  {v | plane v false ∈ U ∧ plane v true ∈ U ∧ f (plane v false) = f (plane v true)}

def planes : ((ι → K) × (ι → K)) ≃ (Bool × ι → K) where
  toFun x
    | (false,i) => x.1 i
    | (true,i) => x.2 i
  invFun v := (plane v false, plane v true)
  left_inv _ := rfl
  right_inv _ := funext fun | (false,_) | (true,_) => rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Fintype ι]

theorem incidence_locus (U : Set (ι → K)) (f : (ι → K) → B) :
    (incidence (locus p U) f).ncard ≤ (locus p (double U f)).ncard := by
  refine ncard_le_ncard_of_injOn planes ?_ planes.injective.injOn (finite_locus p _)
  rintro z ⟨h₁,h₂,h⟩
  exact ⟨⟨h₁.1,h₂.1,h⟩, fun | (false,i) => h₁.2 i | (true,i) => h₂.2 i⟩


/-- A set satisfying the weak version of the Lang-Weil upper bound. -/
def Bound (p d : ℕ) {σ : Type} (X : Set (σ → K)) : Prop :=
  100 * (locus p X).ncard ≤ 101 * p ^ d

def principal (P : MvPolynomial ι K) : Set (ι → K) := {x | P.eval x ≠ 0}

/-- If the target group and the double-fibre locus satisfy good
upper bounds, then all rational points are quotients of two images. -/
theorem quotient
    {n : Type} [Fintype n] [DecidableEq n] {G : Model n}
    (h : G.IsGroup K) {d e} (he : e + d = 2 * Fintype.card ι)
    {P : MvPolynomial ι K} (hP : P ≠ 0) (hdeg : 10 * P.totalDegree ≤ p)
    {f : (ι → K) → GL n K} (hf : MapsTo f (locus p (principal P)) (rp (K := K) p G))
    (hz : Bound p e (double (principal P) f))
    (hd : Bound p d (glEntries '' G.pts K))
    {x} (hx : x ∈ rp (K := K) p G) :
    ∃ u ∈ locus p (principal P), ∃ v ∈ locus p (principal P), x = f u * (f v)⁻¹ :=
  exists_div_of_incidence _ (finite_rp p _) (Fact.out : p.Prime).pos he (finite_locus p _)
    f hf (principal_many p hP hdeg)
    ((Nat.mul_le_mul_left _ (incidence_locus p _ f)).trans hz)
    ((Nat.mul_le_mul_left _ (ncard_rp_le p h)).trans hd) hx


/-! ### Generating by prime-to-p elements -/

section

variable {M : Type} [Group M]

def core (p : ℕ) (S : Subgroup M) : Subgroup M :=
  Subgroup.closure {x | x ∈ S ∧ (orderOf x).Coprime p}

variable {S : Subgroup M}

omit [Fact p.Prime] in
theorem core_le : core p S ≤ S := (Subgroup.closure_le _).mpr (fun _ hx => hx.1)

omit [Fact p.Prime] in
theorem mem_core_of_pow {x} (hx : x ∈ S) {m : ℕ} (hm : m.Coprime p) (h : x^m = 1) :
    x ∈ core p S :=
  Subgroup.subset_closure ⟨hx, hm.of_dvd_left (orderOf_dvd_of_pow_eq_one h)⟩

omit [Fact p.Prime] in
theorem conj_mem_core (g : M) (h : ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    {x} (hx : x ∈ core p S) :
    g * x * g⁻¹ ∈ core p S := by
  suffices core p S ≤ (core p S).comap (MulAut.conj g) from this hx
  apply (Subgroup.closure_le _).mpr
  rintro y ⟨hy,hc⟩
  change MulAut.conj g y ∈ core p S
  exact mem_core_of_pow p (h y hy) hc (by rw [← map_pow, pow_orderOf_eq_one, map_one])

end


variable {n : Type} [Fintype n] [DecidableEq n] {G : Model n} {c : Cover G}

/-- The rational points upstairs with desired projection. -/
def target (h : c.IsHom K) (S : Subgroup (GL n K)) :
    Subgroup (GL (Fin c.m) K) where
  carrier := {x | x ∈ rp p c.H ∧ c.q x ∈ core p S}
  one_mem' := ⟨one_mem _, by rw [h.q_one]; exact one_mem _⟩
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨mul_mem hx hy, ?_⟩
    rw [h.q_mul (h.source.mem.mp hx.1) (h.source.mem.mp hy.1)]
    exact mul_mem hx' hy'
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨inv_mem hx, ?_⟩
    rw [h.q_inv (h.source.mem.mp hx.1)]
    exact inv_mem hx'

variable {S : Subgroup (GL n K)}

theorem mem_target (h : c.IsHom K) {x}
    (hx : x ∈ c.H.pts K) (hf : fr p x = x) (hs : c.q x ∈ S)
    {m : ℕ} (hm : m.Coprime p) (he : x^m = 1) :
    x ∈ target p h S :=
  ⟨(mem_rp p h.source).mpr ⟨hx,hf⟩,
    mem_core_of_pow p hs hm (by rw [← q_pow h hx, he, h.q_one])⟩


theorem conj_mem_target (h : c.Isogeny K) {x} (hx : x ∈ c.H.pts K)
    (hf : fr p (c.q x) = c.q x)
    (hn : ∀ z ∈ S, c.q x * z * (c.q x)⁻¹ ∈ S)
    {y} (hy : y ∈ target p h.toIsHom S) :
    x * y * x⁻¹ ∈ target p h.toIsHom S := by
  have hy' := h.source.mem.mp hy.1.1
  refine ⟨lift_conj p h hx hf hy.1, ?_⟩
  rw [h.q_mul (h.source.mul_mem hx hy') (h.source.inv_mem hx), h.q_mul hx hy', h.q_inv hx]
  exact conj_mem_core p _ hn hy.2

theorem discharge (h : c.IsHom K) {d e} (he : e + d = 2 * Fintype.card ι)
    {P : MvPolynomial ι K} (hP : P ≠ 0) (hdeg : 10 * P.totalDegree ≤ p)
    {f : (ι → K) → GL (Fin c.m) K} (hf : MapsTo f (locus p (principal P)) (target p h S))
    (hz : Bound p e (double (principal P) f))
    (hd : Bound p d (glEntries '' c.H.pts K)) :
    (projHom p h).range ≤ core p S := by
  rintro _ ⟨⟨x,hx⟩,rfl⟩
  change c.q x ∈ _
  obtain ⟨u,hu,v,hv,rfl⟩ :=
    quotient p h.source he hP hdeg (fun _ hx => (hf hx).1) hz hd hx
  exact (mul_mem (hf hu) (inv_mem (hf hv))).2

end OAI.NumberTheory.Transcendence.MumfordTate.J.Residual
