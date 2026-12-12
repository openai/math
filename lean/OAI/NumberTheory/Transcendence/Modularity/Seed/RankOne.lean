module

public import OAI.NumberTheory.Transcendence.Modularity.Seed.Atlas

/-!
# Components via rank-one coordinates

Special-type and mixed-type representations (as in `Domains`) are
parameterized here. Care is needed to center all points in the same
residue disk; the redundant scaling variables help with this.

At the generic point, in either case, we exhibit Frobenius and the tame
generator rational in just four parameters. To finish constructing
charts by `Atlas`, it will then suffice to study just one hypersurface.
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Filter Topology IsLocalRing
open Nat (Primes)

variable {p q : Primes}


namespace RankOne

open Atlas

inductive Kind
  | st
  | mix

inductive Var
  | a
  | b
  | c
  | x (i : Fin 2)
  | y (i : Fin 2)
  deriving DecidableEq, Fintype

abbrev Vec (A : Type) := Fin 2 → A

variable {A B : Type}

def pack (a b c : A) (x y : Vec A) : Var → A
  | .a => a
  | .b => b
  | .c => c
  | .x i => x i
  | .y i => y i

def xvec (z : Var → A) : Vec A := z ∘ Var.x
def yvec (z : Var → A) : Vec A := z ∘ Var.y

lemma comp_pack (f : A → B) (a b c : A) (x y : Vec A) :
    f ∘ pack a b c x y = pack (f a) (f b) (f c) (f ∘ x) (f ∘ y) := by
  funext i
  cases i <;> rfl

variable [CommRing A] [CommRing B]

open Matrix (vecMulVec trace det)

def perp (x : Vec A) : Vec A := ![-x 1, x 0]

lemma comp_perp (f : A →+* B) (x : Vec A) :
    f ∘ perp x = perp (f ∘ x) := by
  funext i
  fin_cases i <;> simp [perp]

lemma perp_smul (a : A) (x : Vec A) :
    perp (a • x) = a • perp x := by
  funext i
  fin_cases i <;> simp [perp]

lemma map_vec (f : A →+* B) (x y : Vec A) :
    f.mapMatrix (vecMulVec x y) = vecMulVec (f ∘ x) (f ∘ y) :=
  Matrix.ext fun _ _ ↦ map_mul f _ _

lemma map_smul_matrix (f : A →+* B) (a : A) (m : M₂ A) :
    f.mapMatrix (a • m) = f a • f.mapMatrix m :=
  Matrix.ext fun _ _ ↦ map_mul f _ _

def weight (z : Var → A) : A :=
  z .c * dotProduct (xvec z) (yvec z)

def lead (z : Var → A) : M₂ A :=
  z .c • vecMulVec (xvec z) (yvec z)

def fro (z : Var → A) : Kind → M₂ A
  | .st => z .a • (1 + lead z)
  | .mix => z .a • 1 + z .b • vecMulVec (xvec z) (yvec z)

def monod (z : Var → A) : Kind → M₂ A
  | .st => z .b • vecMulVec (xvec z) (perp (xvec z))
  | .mix => lead z

lemma weight_trace (z : Var → A) :
    weight z = trace (lead z) := by
  rw [lead, Matrix.trace_smul]
  rfl

lemma map_weight (f : A →+* B) (z : Var → A) :
    f (weight z) = weight (f ∘ z) := by
  simp [weight, dotProduct, xvec, yvec]

lemma map_lead (f : A →+* B) (z : Var → A) :
    f.mapMatrix (lead z) = lead (f ∘ z) := by
  rw [lead, map_smul_matrix, map_vec]
  rfl

lemma map_fro (f : A →+* B) (z : Var → A) (k) :
    f.mapMatrix (fro z k) = fro (f ∘ z) k := by
  cases k <;> simp only [fro, map_smul_matrix, map_add, map_one, map_lead, map_vec] <;> rfl

lemma map_monod (f : A →+* B) (z : Var → A) (k) :
    f.mapMatrix (monod z k) = monod (f ∘ z) k := by
  cases k
  · rw [monod, map_smul_matrix, map_vec, comp_perp]; rfl
  · exact map_lead f z

/-! ### OAI.NumberTheory.Transcendence degree -/

variable {K : Type} [Field K]

private lemma dot_field (E : Subfield K) (x y : Vec K) (i : Fin 2) (hi : x i = 1)
    (hx : x (1-i) ∈ E) (hy : y (1-i) ∈ E)
    (ht : dotProduct x y ∈ E) :
    InField E (vecMulVec x y) ∧ InField E (vecMulVec x (perp x)) := by
  have hyi : y i ∈ E := by
    have h : y i = dotProduct x y - x (1-i) * y (1-i) := by
      fin_cases i <;> simp_all [dotProduct]
    rw [h]
    exact sub_mem ht (mul_mem hx hy)
  have cases' (j : Fin 2) : j = i ∨ j = 1-i := by
    fin_cases i <;> fin_cases j <;> decide
  have hx' j : x j ∈ E := by
    rcases cases' j with rfl|rfl
    · rw [hi]; exact one_mem _
    · exact hx
  constructor
  · intro a b
    exact mul_mem (hx' a) (by rcases cases' b with rfl|rfl <;> assumption)
  · intro a b
    refine mul_mem (hx' a) ?_
    fin_cases b
    · exact neg_mem (hx' _)
    · exact hx' _

lemma field (k : Kind) (z : Var → K) (hn : weight z ≠ 0) :
    ∃ u : Quad → K, ∀ E : Subfield K, weight z ∈ E → (∀ i, u i ∈ E) →
      InField E (fro z k) ∧ InField E (monod z k) := by
  obtain ⟨hc,hn⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨i,hi⟩ : ∃ i, xvec z i ≠ 0 := by
    by_contra! h
    exact hn (by simp [dotProduct,h])
  let t := xvec z i
  let x := t⁻¹ • xvec z
  let y := (t * z .c) • yvec z
  have xi : x i = 1 := inv_mul_cancel₀ hi
  have tx : t • x = xvec z := smul_inv_smul₀ hi _
  have hl : vecMulVec x y = lead z := by
    unfold y lead
    rw [Matrix.vecMulVec_smul, mul_comm, mul_smul, ← Matrix.smul_vecMulVec t, tx]
  let b := match k with
    | Kind.st => z .b * t * t
    | Kind.mix => z .b / z .c
  let u : M₂ K := !![z .a, b; x (1-i), y (1-i)]
  refine ⟨fun a ↦ u a.1 a.2, fun E he hu ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := dot_field E x y i xi (hu (1,0)) (hu (1,1))
    (show trace (vecMulVec x y) ∈ E from by rw [hl, ← weight_trace]; exact he)
  rw [hl] at h₁
  have ha : z .a ∈ E := hu (0,0)
  have hb : b ∈ E := hu (0,1)
  cases k
  · refine ⟨((InField.one E).add h₁).smul ha, ?_⟩
    rw [monod, ← tx, perp_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
      smul_smul (z .b), smul_smul]
    exact h₂.smul hb
  · refine ⟨((InField.one E).smul ha).add ?_, h₁⟩
    rw [← div_mul_cancel₀ (z .b) hc, mul_smul]
    exact h₁.smul hb

lemma thin (k : Kind) (S : CNL A) (z : Var → S) (hn : weight z ≠ 0)
    (w : A) (hw : weight z = algebraMap A S w) :
    ThinPair S (fro z k) (monod z k) := by
  intro L _ _ j hj
  have hne : weight (j.toRingHom ∘ z) ≠ 0 := by
    rw [← map_weight]
    exact (map_ne_zero_iff j hj).mpr hn
  obtain ⟨u,hu⟩ := field k _ hne
  simp_rw [map_fro,map_monod]
  refine ⟨u,fun E he ↦ hu E ?_⟩
  rw [← map_weight, hw]
  exact j.commutes w ▸ he w

/-! ### Factoring matrices -/

lemma minor (m : M₂ A) (hd : det m = 0) (i a j b) :
    m i j * m a b = m a j * m i b := by
  by_cases hia : i = a
  · rw [hia]
  by_cases hjb : j = b
  · rw [hjb, mul_comm]
  have ha : a = 1-i := by fin_cases a <;> fin_cases i <;> first | rfl | contradiction
  have hb : b = 1-j := by fin_cases b <;> fin_cases j <;> first | rfl | contradiction
  subst a b
  rw [Matrix.det_fin_two, sub_eq_zero] at hd
  fin_cases i <;> fin_cases j <;> simp <;> first
    | rw [hd, mul_comm]
    | rw [← hd, mul_comm]

lemma factor (m : M₂ (OBar p)) (hd : det m = 0) (hn : m ≠ 0) :
    ∃ (c : OBar p) (x y : Vec (OBar p)) (i j : Fin 2),
      m = c • vecMulVec x y ∧ x i = 1 ∧ y j = 1 ∧ c ≠ 0 := by
  obtain ⟨⟨i,j⟩,hm⟩ := Finite.exists_max (fun z : Quad ↦ ‖m z.1 z.2‖)
  let c := m i j
  have dvd (a b) : c ∣ m a b := dvd_iff_norm_le.mpr (hm (a,b))
  have hc : c ≠ 0 := fun e ↦ hn (Matrix.ext fun a b ↦
    zero_dvd_iff.mp (e ▸ dvd a b))
  choose x hx using (fun a ↦ dvd a j)
  choose y hy using (fun b ↦ dvd i b)
  refine ⟨c,x,y,i,j,Matrix.ext fun a b ↦ ?_, ?_, ?_, hc⟩
  · apply mul_left_cancel₀ hc
    rw [minor m hd i a j b, hx, hy]
    change c * _ * (c * _) = c * (c * (_ * _))
    ring
  · exact mul_left_cancel₀ hc ((hx i).symm.trans (mul_one _).symm)
  · exact mul_left_cancel₀ hc ((hy j).symm.trans (mul_one _).symm)

lemma factor_perp (n : M₂ A) (ht : trace n = 0) (x : Vec A)
    (hx : n.mulVec x = 0) (i : Fin 2) (hi : x i = 1) :
    ∃ b : A, n = b • vecMulVec x (perp x) := by
  have h₀ := congrFun hx 0
  have h₁ := congrFun hx 1
  simp only [Matrix.mulVec, trace, Matrix.diag_apply, dotProduct, Fin.sum_univ_two,
    Pi.zero_apply] at h₀ h₁ ht
  fin_cases i
  · change x 0 = _ at hi
    rw [hi] at h₀ h₁
    refine ⟨n 0 1, Matrix.ext fun a b ↦ ?_⟩
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp [perp,hi]
    · linear_combination h₀
    · linear_combination h₁ + x 1 * (h₀ - ht)
    · linear_combination ht - h₀
  · change x 1 = _ at hi
    rw [hi] at h₀ h₁
    refine ⟨-n 1 0, Matrix.ext fun a b ↦ ?_⟩
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp [perp,hi]
    · linear_combination ht - h₁
    · linear_combination h₀ + x 0 * (h₁ - ht)
    · linear_combination h₁

lemma span_scalar [IsLocalRing A] (m f : M₂ A) (hd : det m = 0)
    (hne : (residue A).mapMatrix m ≠ 0)
    (hc : f * m = m * f) (s : ResidueField A)
    (hs : (residue A).mapMatrix f = s • 1) :
    ∃ a b : A, f = a • 1 + b • m ∧ residue _ a = s ∧ residue _ b = 0 := by
  have hn (t : ResidueField A) : (residue A).mapMatrix m ≠ t • 1 := fun e ↦ by
    have hz : t = 0 := by
      have := congrArg (residue A) hd
      rwa [RingHom.map_det, e, map_zero, Matrix.det_smul, Matrix.det_one, mul_one,
        Fintype.card_fin, sq_eq_zero_iff] at this
    exact hne (by rw [e,hz,zero_smul])
  obtain ⟨z,hz,hp⟩ := exists_pairing_one m (hn _)
  have h := pair_extend m z f hc
  rw [pair_self hz hp, one_mul, pair, polar_two, add_assoc, add_sub_cancel_left] at h
  let b := trace (z*f)
  let a := trace (m * (z*f)) - trace m * b
  have hb : residue _ b = 0 := by
    unfold b
    have tr (w : M₂ A) :
        residue A (trace w) = trace ((residue A).mapMatrix w) := by simp [trace]
    rw [tr, map_mul, hs, mul_smul_comm, mul_one, Matrix.trace_smul,
      ← tr, hz, map_zero, smul_zero]
  have he : f = a • 1 + b • m := h.symm.trans (add_comm ..)
  refine ⟨a,b,he,?_,hb⟩
  have := congrArg (residue A).mapMatrix he
  rw [hs, map_add, map_smul_matrix, map_smul_matrix, hb, zero_smul, add_zero, map_one] at this
  exact smul_left_injective _ one_ne_zero this.symm

lemma shrink {I : Type} [Finite I] [Nonempty I] (w : I → OBar p)
    (hw : ∀ i, residue _ (w i) = 0) :
    ∃ (t : OBar p) (v : I → OBar p), (∀ i, w i = t^2 * v i) ∧
      residue _ t = 0 ∧ ∀ i, residue _ (v i) = 0 := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j ↦ ‖w j‖)
  obtain ⟨t, -, ht, hp⟩ := exists_puff p 2 (res_zero.mp (hw i))
  have h j : ‖w j‖ < ‖t^2‖ := by rw [norm_pow]; exact (hi j).trans_lt hp
  choose v hv using fun j ↦ dvd_iff_norm_le.mpr (h j).le
  refine ⟨t,v,hv,res_zero.mpr ht,fun j ↦ res_zero.mpr ?_⟩
  refine lt_of_not_ge fun he ↦ (h j).not_ge ?_
  rw [hv,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) he

lemma res_vec {t : OBar p} (ht : residue _ t = 0) (x : Vec (OBar p)) :
    residue _ ∘ (t • x) = (0 : Vec (kBar p)) := by
  funext i
  simp [ht]

def Centered (ρ : Res p) (P : RepO p q → Prop) (k : Kind) (w : OBar p) : Prop :=
  ∃ r : Var → kBar p, ∀ s, Point ρ P s → ∃ z : Var → OBar p,
    residue _ ∘ z = r ∧ weight z = w ∧ fro z k = phi s ∧ monod z k = N s

variable {ρ : Res p}

/-! ### Mixed type -/

lemma centered_mix {d : (OBar p)ˣ} (h : ScalarSpot ρ q) (hd : d ≠ 1) :
    Centered (q := q) ρ (MixType d) .mix (d.val - 1) := by
  obtain ⟨r,-,hr⟩ := h.phi
  refine ⟨pack r 0 0 0 0, fun s hs ↦ ?_⟩
  have ht : trace (N s) = d.val - 1 := by rw [hs.good.1.N_trace, hs.good.2]
  have hn : N s ≠ 0 := fun e ↦ hd (Units.ext (sub_eq_zero.mp
    (by rw [Units.val_one, ← ht, e, Matrix.trace_zero])))
  have co := hs.good.1.phi_commute (hs.mix_tame h) (hs.good.2.symm ▸ hd)
  obtain ⟨c,x,y,i,j,he,hx,hy,hc⟩ := factor _ hs.good.1.N_det hn
  let m := vecMulVec x y
  have hm : m i j = 1 := by unfold m; rw [Matrix.vecMulVec_apply, hx, hy, mul_one]
  have hn' : (residue _).mapMatrix m ≠ 0 := fun e ↦
    one_ne_zero (by
      rw [← map_one (residue (OBar p)), ← hm]
      exact congrArg (fun z ↦ z i j) e)
  have hdet : det m = 0 := by simp [m,Matrix.det_fin_two,Matrix.vecMulVec_apply]; ring
  rw [he, mul_smul_comm, smul_mul_assoc] at co
  obtain ⟨a,b,hf,ha,hb⟩ := span_scalar m (phi s) hdet hn'
    (smul_right_injective _ hc co) r (by rw [← hr, ← hs.reduce]; rfl)
  have hcr : residue _ c = 0 := by
    have hn₀ : N s.reduceBar = 0 := by
      rw [hs.reduce, N, h.unram_bar _ (tau_mem q), Units.val_one, sub_self]
    rw [GR.reduceBar, N_map, he, map_smul_matrix, smul_eq_zero] at hn₀
    exact hn₀.resolve_right hn'
  obtain ⟨t,v,hv,ht',hvr⟩ := shrink (fun z : Bool ↦ cond z b c) (by rintro (_|_) <;> assumption)
  let z := pack a (v true) (v false) (t • x) (t • y)
  have he' : lead z = N s := by
    change (v false) • vecMulVec (t • x) (t • y) = _
    have ce : c = t^2 * v false := hv false
    rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul t,
      smul_smul, mul_comm, ← sq, ← ce, ← he]
  refine ⟨z,?_,by rw [weight_trace, he', ht], ?_,he'⟩
  · unfold z
    rw [comp_pack,ha,hvr,hvr,res_vec ht',res_vec ht']
  · change a • 1 + (v true) • vecMulVec (t • x) (t • y) = _
    have be : b = t^2 * v true := hv true
    rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul t,
      smul_smul, mul_comm, ← sq, ← be, hf]

/-! ### Centering rank-one coordinates for special type -/

structure PairData (m n : M₂ A) (x y : Vec A) (b : A) : Prop where
  left : vecMulVec x y = m
  right : b • vecMulVec x (perp x) = n

namespace PairData

lemma map {m n : M₂ A} {x y b} (h : PairData m n x y b) (f : A →+* B) :
    PairData (f.mapMatrix m) (f.mapMatrix n) (f ∘ x) (f ∘ y) (f b) :=
  ⟨by rw [← h.left, map_vec],
    by rw [← h.right, map_smul_matrix, map_vec, comp_perp]⟩

lemma scale {m n : M₂ A} {x y b} {t : A}
    (h : PairData m n x (t • y) (t^2 * b)) :
    PairData m n (t • x) y b where
  left := by rw [← h.left, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
  right := by rw [← h.right, perp_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul t, smul_smul, mul_comm, ← sq]

lemma perp_nonzero {x : Vec K} (hx : x ≠ 0) : perp x ≠ 0 := by
  intro he
  apply hx
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  simp only [perp, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at h₀ h₁
  funext i; fin_cases i <;> assumption

lemma unique {m n : M₂ K} {x y z b c}
    (h : PairData m n x y b) (h' : PairData m n x z c) (hx : x ≠ 0) :
    y = z ∧ b = c := by
  have hz : vecMulVec x (y-z) = 0 := by rw [Matrix.vecMulVec_sub, h.left, h'.left, sub_self]
  exact ⟨sub_eq_zero.mp ((Matrix.vecMulVec_eq_zero.mp hz).resolve_left hx),
    smul_left_injective _ (Matrix.vecMulVec_ne_zero hx (perp_nonzero hx))
      (h.right.trans h'.right.symm)⟩

private lemma scale_aux {m : M₂ K} (hne : m ≠ 0) {x x' y y' : Vec K}
    (he : vecMulVec x y = m) (he' : vecMulVec x' y' = m) :
    ∃ (t : K), t • x = x' ∧ t ≠ 0 ∧ x' ≠ 0 := by
  have hz := Matrix.vecMulVec_eq_zero.not.mp (he' ▸ hne)
  rw [not_or] at hz
  obtain ⟨j,hj⟩ : ∃ j, y' j ≠ 0 := Function.ne_iff.mp hz.2
  have ht : (y j / y' j) • x = x' := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← mul_div_assoc, div_eq_iff hj]
    exact congrArg (fun z ↦ z i j) (he.trans he'.symm)
  exact ⟨_, ht, fun e ↦ hz.1 (by rw [← ht,e,zero_smul]), hz.1⟩

lemma proportional {m n : M₂ K} {x x' y y' b b'}
    (h : PairData m n x y b) (h' : PairData m n x' y' b') (hne : m ≠ 0 ∨ n ≠ 0) :
    ∃ (t : K), t • x = x' ∧ t ≠ 0 ∧ x' ≠ 0 := by
  rcases hne with hne|hne
  · exact scale_aux hne h.left h'.left
  · exact scale_aux hne ((Matrix.vecMulVec_smul ..).trans h.right)
      ((Matrix.vecMulVec_smul ..).trans h'.right)

local notation "r" => residue (OBar p)

lemma center {m₀ n₀ : M₂ (kBar p)}
    (hex : ∃ x y b, PairData m₀ n₀ x y b) :
    ∃ x₀ y₀ b₀, ∀ m n : M₂ (OBar p),
      (r).mapMatrix m = m₀ → (r).mapMatrix n = n₀ →
      (∃ x y b, PairData m n x y b ∧ r ∘ x ≠ 0) →
      ∃ x y b, PairData m n x y b ∧ r ∘ x = x₀ ∧ r ∘ y = y₀ ∧ r b = b₀ := by
  by_cases hne : m₀ ≠ 0 ∨ n₀ ≠ 0
  · obtain ⟨x₀,y₀,b₀,h₀⟩ := hex
    refine ⟨x₀,y₀,b₀, ?_⟩
    rintro m n rfl rfl ⟨x,y,b,h,-⟩
    obtain ⟨t,ht,ht',hx⟩ := (h.map r).proportional h₀ hne
    obtain ⟨u,rfl⟩ := unit_lift ht'
    have hs : PairData m n (u.val • x) (u⁻¹.val • y) (u⁻¹.val^2 * b) := by
      apply scale
      rw [smul_smul, Units.mul_inv, one_smul, ← mul_assoc, ← mul_pow,
        Units.mul_inv, one_pow, one_mul]
      exact h
    have he : r ∘ (u.val • x) = x₀ := by
      rw [← ht]
      exact funext fun i ↦ map_mul r _ _
    have hm := hs.map r
    rw [he] at hm
    exact ⟨_,_,_,hs,he,hm.unique h₀ hx⟩
  · push Not at hne
    obtain ⟨rfl,rfl⟩ := hne
    refine ⟨0,0,0, ?_⟩
    rintro m n hm hn ⟨x,y,b,h,hx⟩
    have h' := h.map r
    rw [hm,hn] at h'
    obtain ⟨hy,hb⟩ := h'.unique ⟨Matrix.vecMulVec_zero _,zero_smul _ _⟩ hx
    obtain ⟨t,v,hv,ht,hvr⟩ := shrink (fun i : Option (Fin 2) ↦ i.elim b y)
      (by rintro (_|j); exact hb; exact congrFun hy j)
    refine ⟨t • x, t • (v ∘ some), v none, ?_, res_vec ht _, res_vec ht _, hvr none⟩
    apply scale
    have ey : y = t^2 • (v ∘ some) := funext fun i ↦ hv (some i)
    have eb : b = t^2 * v none := hv none
    rw [smul_smul, ← sq, ← ey, ← eb]
    exact h

end PairData

lemma q_nonzero (p q : Primes) : (q.val : OBar p) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast q.prop.one_lt.ne')

lemma special_phase {r : kBar p} (ne : q ≠ p) {s : RepO p q} (hs : Point ρ (StType r) s) :
    Tame s ∧
    ∃ (a : OBar p) (m : M₂ (OBar p)),
      residue _ a = r ∧
      (residue _).mapMatrix m = r⁻¹ • phi (ρ.toBar.loc q) - 1 ∧
      trace m = q.val - 1 ∧
      a • (1+m) = phi s ∧
      ∃ x y b, PairData m (N s) x y b ∧ residue _ ∘ x ≠ 0 := by
  obtain ⟨a,h,rfl⟩ := hs.good
  have ht := h.toUni.tame ne hs.continuous
  obtain ⟨u,rfl⟩ := h.isUnit
  let f := u⁻¹.val • phi s
  have tf : trace f = q.val + 1 := by
    rw [Matrix.trace_smul, phi, ← GR.tr, h.trace_phi, smul_eq_mul,
      mul_comm, mul_assoc, Units.mul_inv, mul_one]
  have df : det f = q.val := by
    rw [Matrix.det_smul, phi, ← GR.det_apply, h.det_phi, Fintype.card_fin,
      mul_comm, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  let m := f - 1
  have dm : det m = 0 := det_minus f (by rw [tf,df,add_comm])
  have tm : trace m = q.val - 1 := by
    simp [m,tf]
    ring
  have mn : m ≠ 0 := fun e ↦ q_nonzero _ _ (by rw [← tm,e,Matrix.trace_zero])
  refine ⟨ht,u.val,m,rfl,?_,tm,?_,?_⟩
  · have he : (residue _ u.val)⁻¹ = residue _ u⁻¹.val :=
      inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])
    unfold m f
    rw [map_sub,map_one,map_smul_matrix,he, ← hs.reduce]
    rfl
  · unfold m f
    rw [add_sub_cancel, smul_smul, Units.mul_inv, one_smul]
  · have hz : N s * m = 0 := by
      unfold m f
      rw [mul_sub, mul_one, mul_smul_comm, h.N_mul ht, smul_smul, Units.inv_mul,
        one_smul, sub_self]
    obtain ⟨c,x,y,i,-,he,hi,-⟩ := factor m dm mn
    rw [← Matrix.vecMulVec_smul] at he
    rw [he, Matrix.mul_vecMulVec, Matrix.vecMulVec_eq_zero] at hz
    obtain ⟨b,hb⟩ := factor_perp (N s) h.toUni.N_trace x (hz.resolve_right
      (fun e ↦ mn (by rw [he,e,Matrix.vecMulVec_zero]))) i hi
    refine ⟨_,_,_, ⟨he.symm,hb.symm⟩, fun e ↦ one_ne_zero (α := kBar p) ?_⟩
    simpa [hi] using congrFun e i

lemma centered_st {r : kBar p} (ne : q ≠ p) (hex : ∃ s : RepO p q, Point ρ (StType r) s) :
    Centered (q := q) ρ (StType r) .st (q.val - 1) := by
  let m₀ := r⁻¹ • phi (ρ.toBar.loc q) - 1
  let n₀ := N (ρ.toBar.loc q)
  have hn {s : RepO p q} (hs : Point ρ (StType r) s) :
      (residue _).mapMatrix (N s) = n₀ := by rw [← N_map, ← GR.reduceBar, hs.reduce]
  have h₀ : ∃ x y b, PairData m₀ n₀ x y b := by
    obtain ⟨s,hs⟩ := hex
    obtain ⟨_,m,-,he,-,-,x,y,b,h,-⟩ := (special_phase ne hs).2
    have hh := h.map (residue _)
    rw [he, hn hs] at hh
    exact ⟨_,_,_,hh⟩
  obtain ⟨x₀,y₀,b₀,hc⟩ := PairData.center h₀
  refine ⟨pack r b₀ 1 x₀ y₀, fun s hs ↦ ?_⟩
  obtain ⟨a,m,ha,hm,tm,hf,h⟩ := (special_phase ne hs).2
  obtain ⟨x,y,b,hd,hx,hy,hb⟩ := hc _ _ hm (hn hs) h
  have hl : lead (pack a b 1 x y) = m := (one_smul _ _).trans hd.left
  exact ⟨pack a b 1 x y, by rw [comp_pack,ha,hb,map_one,hx,hy],
    by rw [weight_trace,hl,tm], by rw [fro,hl,← hf]; rfl, hd.right⟩

end RankOne

end OAI.NumberTheory.Transcendence.Modularity.Seed
