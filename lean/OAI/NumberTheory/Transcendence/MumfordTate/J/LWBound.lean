module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LWDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualRational
import OAI.NumberTheory.Transcendence.MumfordTate.J.LWJet


noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.LW

open Residual MvPolynomial

variable {ι K : Type} [Field K] {d D r k m e b p : ℕ}

section Cost

/-- Auxiliary polynomial pairing v^[p] with the dual tuple. -/
def auxPoly (t : Fin d) (c : Rect k r → Poly d K) (p : ℕ) : Poly d K :=
  ∑ j, (vmon t j)^p * c j

def auxCost (D r k b p : ℕ) : ℕ :=
  p * (k + r*D) + b*D

def smallPoly (t : Fin d) (p : ℕ) : Poly d K :=
  X (some t)^p - X (some t)

def bumpPoly (i : Var d) (z : K) (p : ℕ) : Poly d K :=
  1 - (X i - C z)^(p-1)

def lagPoly (t : Fin d) (z : Var d → K) (p : ℕ) : Poly d K :=
  bumpPoly (some t) (z (some t)) p * bumpPoly none (z none) p

variable {t : Fin d}
variable {R : Type} [CommRing R] [Algebra K R]
variable (q : Poly d K →ₐ[K] R) (V : ℕ →o Submodule K R)
variable (hbase : ∀ i, Cost V (q (X (some i))) 1)
variable (hy : Cost V (q (X none)) D)

include hbase hy in
theorem aux_cost (hD : 0 < D) (c : Rect k r → Poly d K)
    (hc : ∀ j, (c j).totalDegree ≤ b) :
    Cost V (q (auxPoly t c p)) (auxCost D r k b p) := by
  rw [auxPoly, map_sum]
  apply cost_sum
  intro j _
  rw [map_mul, map_pow, vmon, map_mul, map_pow, map_pow]
  unfold auxCost
  refine Cost.mul (Cost.pow ?_ _) (cost_poly q _ (hc j) ?_)
  · exact (((hbase t).pow _).mono (by rw [mul_one]; exact j.1.isLt.le)).mul
      ((hy.pow _).mono (Nat.mul_le_mul_right _ j.2.isLt.le))
  · rintro (_|i)
    · exact hy
    · exact (hbase i).mono hD

include hbase in
theorem small_cost (hp : 0 < p) : Cost V (q (smallPoly t p)) p := by
  rw [smallPoly, map_sub, map_pow]
  exact (((hbase t).pow _).mono (by rw [mul_one])).sub ((hbase t).mono hp)

theorem bump_cost {i : Var d} {n : ℕ} (h : Cost V (q (X i)) n) (z : K) :
    Cost V (q (bumpPoly i z p)) (p*n) := by
  rw [bumpPoly, map_sub, map_one, map_pow, map_sub,
    show C z = algebraMap K _ z from rfl, AlgHom.commutes]
  exact (cost_one.mono (Nat.zero_le _)).sub
    (((h.sub ((cost_scalar _).mono (Nat.zero_le _))).pow _).mono
      (Nat.mul_le_mul_right _ (Nat.sub_le ..)))

include hbase hy in
theorem lag_cost (z : Var d → K) :
    Cost V (q (lagPoly t z p)) (p * (1+D)) := by
  rw [lagPoly, map_mul, mul_add]
  exact (bump_cost q V (hbase t) _).mul (bump_cost q V hy _)

theorem y_cost (f : Fin r → Base d K) (hf : ∀ j, (f j).totalDegree ≤ D)
    (h : q (relPoly f) = 0) (t : Fin d)
    (hb : ∀ i, Cost (pieces K (q (X (some t))) (q (X none)) r) (q (X (some i))) 1) :
    Cost (pieces K (q (X (some t))) (q (X none)) r) (q (X none)) D := by
  apply pieces_y _ _ _ _ (fun j => q (rename some (f j)))
  · simpa only [relPoly, map_sub, map_pow, map_sum, map_mul, sub_eq_zero] using h
  · intro j
    rw [← mul_one D]
    apply cost_poly (q.comp (rename some)) (f j) (hf j)
    intro i
    rw [AlgHom.comp_apply, rename_X]
    exact hb i

end Cost

section Eval

variable {t : Fin d} {dt dy : Poly d K}

theorem vf_base_eq :
    vf t dt dy (X (some t)) = dt := by simp [vf]

theorem vf_base_ne (i : Fin d) (hi : i ≠ t) :
    vf t dt dy (X (some i)) = 0 := by simp [vf, hi]

variable [CharP K p]

theorem vf_pow_p (g : Poly d K) :
    vf t dt dy (g^p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul]
  rw [← map_natCast (algebraMap K (Poly d K)), CharP.cast_eq_zero K p, map_zero, zero_mul]

variable {z : Var d → K} (hz : z ∈ Grid p _)
include hz

theorem aux_eval (c : Rect k r → Poly d K) (i : ℕ) :
    aeval z (dn (vf t dt dy) i (auxPoly t c p)) = eval z (pairing t dt dy c i) := by
  rw [auxPoly, map_sum, map_sum, pairing, map_sum, aeval_eq_eval]
  apply Finset.sum_congr rfl
  intro j _
  rw [dn_mul_const _ _ (vf_pow_p _), dn_iter, map_mul, map_mul, map_pow]
  suffices (eval z (vmon t j) : K)^p = eval z (vmon t j) by rw [this, vfIt]
  rw [vmon, map_mul, map_pow, map_pow, eval_X, eval_X, mul_pow, pow_right_comm _ _ p,
    pow_right_comm _ _ p, hz, hz]

theorem small_exact (h : eval z dt ≠ 0) :
    ExactOrder (vf t dt dy) (aeval z) (smallPoly t p) 1 := by
  constructor
  · intro i hi
    rw [show i = 0 by omega, dn_zero, smallPoly, map_sub, map_pow, aeval_X, hz, sub_self]
  · rw [dn_one, smallPoly, map_sub, vf_pow_p, vf_base_eq, map_sub, map_zero, aeval_eq_eval,
      sub_ne_zero]
    exact Ne.symm h

variable [Fact p.Prime]

omit hz [CharP K p] in
theorem lag_self : aeval z (lagPoly t z p) = 1 := by
  have hp : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
  simp [lagPoly, bumpPoly, hp]

theorem bump_zero {z' : Var d → K} (hz' : z' ∈ Grid p _)
    {i : Var d} (hne : z i ≠ z' i) :
    aeval z (bumpPoly i (z' i) p) = 0 := by
  have h : (z i - z' i)^(p-1) = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le,
      sub_pow_char, hz, hz']
  rw [aeval_eq_eval, bumpPoly, map_sub, map_one, map_pow, map_sub, eval_X, eval_C, h, sub_self]

theorem lag_zero {z' : Var d → K} (hz' : z' ∈ Grid p _)
    (hslice : ∀ i ≠ t, z (some i) = z' (some i)) (hne : z ≠ z') :
    aeval z (lagPoly t z' p) = 0 := by
  rw [lagPoly, map_mul]
  by_cases ht : z (some t) = z' (some t)
  · have hy : z none ≠ z' none := by
      intro hy
      apply hne
      funext v
      cases v with
      | none => exact hy
      | some i =>
        by_cases hi : i = t
        · exact hi ▸ ht
        · exact hslice i hi
    rw [bump_zero hz hz' hy, mul_zero]
  · rw [bump_zero hz hz' ht, zero_mul]

end Eval

section Line

variable (t : Fin d) (dt dy : Poly d K) (f : Fin r → Base d K)
    (c : Rect k r → Poly d K) {S : Type} (z : S → Var d → K)

abbrev idealOn (N : ℕ) :=
  vanishIdeal (vf t dt dy) (fun s => aeval (z s)) N

abbrev qmap (N : ℕ) :=
  Ideal.Quotient.mkₐ K (idealOn t dt dy z N)

variable {t dt dy f c z}

theorem line_rel (hz : ∀ s, JetPoint t dt dy f c m (e*m) (z s)) :
    qmap t dt dy z (e*m) (relPoly f) = 0 := by
  apply (vanishIdeal_zero_iff _).mpr
  intro s i hi
  rw [dn_iter, aeval_eq_eval]
  exact (hz s).2.1 i hi

theorem line_const {i : Fin d} (hi : i ≠ t) {a : K} (h : ∀ s, z s (some i) = a) (N : ℕ) :
    qmap t dt dy z N (X (some i)) = algebraMap K _ a := by
  rw [← AlgHom.commutes (qmap t dt dy z N), ← sub_eq_zero, ← map_sub]
  apply (vanishIdeal_zero_iff _).mpr
  intro s j _
  cases j with
  | zero =>
    rw [dn_zero, map_sub, aeval_X, h, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  | succ j =>
    rw [dn_succ, map_sub, vf_base_ne i hi, Derivation.map_algebraMap, sub_self,
      map_zero, map_zero]

theorem line_arith {s : ℕ} (hp : threshold D m e b < p) (hsz : Sized D r k m e)
    (h : e*m * s ≤ (e * auxCost D r k b p + m * p + p*(1+D) + 1)*r) :
    200*s ≤ 201*p := by
  obtain ⟨_,_,hm,he,hs⟩ := hsz
  unfold threshold at hp
  have hu : auxCost D r k b p ≤ p * (k + r*D + 1) := by
    unfold auxCost
    rw [mul_add p _ 1, mul_one, mul_comm b D]
    omega
  have ht : e * auxCost D r k b p + m * p + p*(1+D) + 1 ≤ slope D r k m e * p := by
    rw [slope, show
      (e * (k + r*D + 1) + m + (D+2))*p =
      e * (p * (k + r*D + 1)) + m*p + p*(1+D) + p by ring]
    have := Nat.mul_le_mul_left e hu
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos he hm)
  calc
    e*m * (200*s) = 200 * (e*m*s) := by ring
    _ ≤ 200 * (slope D r k m e * p * r) :=
        Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ ht))
    _ = 200*r*slope D r k m e * p := by ring
    _ ≤ 201 * (e*m) * p := Nat.mul_le_mul_right _ hs
    _ = e*m * (201*p) := by ring

/-- Count projected points z along a single line. -/
theorem line_bound [Fact p.Prime] [CharP K p] [Fintype S]
    (hp : threshold D m e b < p) (hsz : Sized D r k m e)
    (hf : ∀ i, (f i).totalDegree ≤ D) (hc : ∀ j, (c j).totalDegree ≤ b)
    (hz : ∀ s, JetPoint t dt dy f c m (e*m) (z s))
    (hg : ∀ s, z s ∈ Grid p _)
    (hinj : Function.Injective z)
    (hline : ∀ i ≠ t, ∃ a, ∀ s, z s (some i) = a) :
    200 * Fintype.card S ≤ 201 * p := by
  apply line_arith hp hsz
  obtain ⟨hD,hr,hm,-⟩ := hsz
  have hp' : e*m < p := by unfold threshold at hp; omega

  let q := qmap t dt dy z (e*m)
  let V := pieces K (q (X (some t))) (q (X none)) r
  have hb (i : Fin d) : Cost V (q (X (some i))) 1 := by
    by_cases hi : i = t
    · rw [hi]
      exact pieces_x _ _ _ _
    obtain ⟨a,ha⟩ := hline i hi
    rw [line_const hi ha]
    exact (cost_scalar _).mono (Nat.zero_le _)
  have hy : Cost V (q (X none)) D := y_cost q f hf (line_rel hz) _ hb

  refine (block_count (δ := vf t dt dy) (atPt := fun s => aeval (z s))
    hm hp' (auxPoly t c p) (smallPoly t p) ?_
    (fun s => small_exact (hg s) (hz s).1)
    (fun s => lagPoly t (z s) p) (fun _ => lag_self) ?_
    V (pieces_one _ _ _ _ hr) (pieces_fin _ _ _ _)
    (aux_cost q V hb hy hD _ hc)
    (small_cost q V hb (Fact.out : p.Prime).pos)
    (fun s => lag_cost q V hb hy _)).trans (pieces_dim ..)
  · intro s
    constructor
    · intro i hi
      rw [aux_eval (hg s)]
      exact (hz s).2.2.1 i hi
    · rw [aux_eval (hg s)]
      exact (hz s).2.2.2
  · intro s s' hne
    apply lag_zero (hg s') (hg s) _ (fun h => hne (hinj h.symm))
    intro i hi
    obtain ⟨_,ha⟩ := hline i hi
    rw [ha, ha]

end Line

open Set

theorem fibre_count {A B : Type} (f : A → B) {s : Set A} {t : Set B} {N M : ℕ}
    (hs : s.Finite) (ht : t.Finite) (hm : MapsTo f s t)
    (hb : ∀ v, N * {z ∈ s | f z = v}.ncard ≤ M) :
    N * s.ncard ≤ t.ncard * M := by
  classical
  have h : MapsTo f (hs.toFinset : Set A) (ht.toFinset : Set B) := by simpa
  rw [s.ncard_eq_toFinset_card hs, t.ncard_eq_toFinset_card ht,
    Finset.card_eq_sum_card_fiberwise h, Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => M) ?_).trans (by simp)
  intro v _
  rw [← ncard_coe_finset]
  simpa only [Finset.coe_filter, Finite.mem_toFinset] using hb v

variable [Fact p.Prime] [CharP K p] [Fintype ι]

theorem project_grid {a : Var d → ι → K} (ha : ∀ i j, ratSmall b (a i j))
    {z : ι → K} (hz : z ∈ Grid p _) : project a z ∈ Grid p _ := by
  intro i
  change frobenius K p _ = project a z i
  rw [project, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨_,_,_,_,_,_,h⟩ := ha i j
  rw [map_mul, show frobenius K p (z j) = _ from hz j, h,
    map_div₀, map_sub, map_natCast, map_natCast, map_natCast]

variable {Y : Set (ι → K)} {a : Var d → ι → K} {exc : Base d K}

theorem good_count
    (hp : threshold D m e b < p) (hsz : Sized D r k m e)
    (ha : ∀ i j, ratSmall b (a i j)) (hs : Separates Y a exc)
    (h : JetData D r k m e b Y a exc) :
    200 * {z ∈ locus p Y | Good a exc z}.ncard ≤ 201 * p^d := by
  obtain ⟨t,dt,_,dy,_,f,hf,c,hc,hj⟩ := h
  let L := {i // i ≠ t}
  let l (z : ι → K) (i : L) := project a z (some i.val)
  let S := {z ∈ locus p Y | Good a exc z}
  have hS : S.Finite := (finite_locus p Y).subset (fun _ hz => hz.1)
  refine (fibre_count (M := 201*p) l hS (finite_Grid p L) ?_ ?_).trans ?_
  · exact fun z hz i => project_grid ha hz.1.2 _
  · intro v
    let T := {z ∈ S | l z = v}
    have hT : T.Finite := hS.subset (fun _ hz => hz.1)
    let := hT.fintype
    rw [← Nat.card_coe_set_eq T, Nat.card_eq_fintype_card]
    refine line_bound (z := fun z : T => project a z.val) (t := t) hp hsz hf hc
      (fun z => hj _ z.prop.1.1.1 z.prop.1.2) (fun z => project_grid ha z.prop.1.1.2) ?_ ?_
    · intro z z' heq
      exact Subtype.ext (hs _ _ z.prop.1.1.1 z'.prop.1.1.1 z.prop.1.2 heq)
    · exact fun i hi => ⟨v ⟨i,hi⟩,fun z => congrFun z.prop.2 ⟨i,hi⟩⟩
  · have hm : Fintype.card L = d - 1 := by
      simp [L]
    rw [ncard_Grid, hm, mul_left_comm, ← pow_succ,
      Nat.sub_add_cancel (by have := t.isLt; omega)]

theorem bad_count (hp : threshold D m e b < p)
    (ha : ∀ i j, ratSmall b (a i j)) (hsmall : SmallFibres Y a b)
    (hd : exc.totalDegree ≤ b) (hne : exc ≠ 0) :
    200 * {z ∈ locus p Y | ¬Good a exc z}.ncard ≤ p^d := by
  let S := {z ∈ locus p Y | ¬Good a exc z}
  have hS : S.Finite := (finite_locus p Y).subset (fun _ hz => hz.1)
  let E := locus p {x | eval x exc = 0}
  have he : E.ncard * p ≤ b * p^d := by
    have hz := zeros p hne
    rw [Fintype.card_fin] at hz
    exact hz.trans (Nat.mul_le_mul_right _ hd)

  refine (fibre_count (M := 200*b) (xproj ∘ project a) hS
    (show E.Finite from finite_locus p _) ?_ ?_).trans ?_
  · exact fun _ hz => ⟨not_not.mp hz.2, fun i => project_grid ha hz.1.2 _⟩
  · intro x
    apply Nat.mul_le_mul_left
    obtain ⟨u,hu⟩ := hsmall x
    refine (ncard_le_ncard (t := range u) ?_ (finite_range u)).trans ?_
    · exact fun z hz => hu z hz.1.1.1 hz.2
    · rw [← image_univ]
      refine (ncard_image_le finite_univ).trans ?_
      simp
  · apply Nat.le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
    rw [mul_right_comm]
    refine (Nat.mul_le_mul_right _ he).trans ?_
    rw [mul_comm b, mul_assoc, mul_comm b]
    apply Nat.mul_le_mul_left
    unfold threshold at hp
    omega

public theorem Cert.bound {h : ℕ} (c : Cert d h Y) (hp : h < p) :
    Bound p d Y := by
  unfold Bound
  rcases c with hsub|⟨D,-,r,-,k,-,m,-,e,-,b,-,ht,hsz,a,ha,hsmall,exc,hd,hne,hsep,hj⟩
  · have := (finite_locus p Y).fintype
    have hle : (locus p Y).ncard ≤ 1 :=
      ncard_le_one_iff_subsingleton.mpr (fun _ hz _ hz' => hsub _ _ hz.1 hz'.1)
    have := pow_pos (Fact.out : p.Prime).pos d
    omega
  · have hg := good_count (ht.trans_lt hp) hsz ha hsep hj
    have hb := bad_count (ht.trans_lt hp) ha hsmall hd hne
    have hs := ncard_union_le {z ∈ locus p Y | Good a exc z} {z ∈ locus p Y | ¬Good a exc z}
    rw [show _ ∪ _ = locus p Y from ?_] at hs
    · omega
    · ext z; simp [← and_or_left, em]

end OAI.NumberTheory.Transcendence.MumfordTate.J.LW
