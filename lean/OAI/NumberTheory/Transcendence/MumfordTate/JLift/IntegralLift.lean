module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Periods
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LocalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.ColumnDescend
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ACScalar

/-!
# Integral enhancement in the covering group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Groups
open Matrix hiding mul_inv_rev

local notation "gm" => GeneralLinearGroup.map

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

open Deep Arith.Local J.Tame

variable {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
  {ρ : GK K →* GL n ℚ_[p]} {μ' : Cochar (Fin c.m) qbar}

local notation "incQ" => (algebraMap ℚ_[p] (Qpbar p))
local notation "incD" => (algebraMap ℚ_[p] (BD p))
local notation "incB" => (algebraMap (Qpbar p) (BD p))

open Topology Filter

lemma ac_mono {e : BasisTate p} {x : BD p} {m n : ℕ}
    (hx : BD.t e ^ m * x ∈ ACBD p) (le : m ≤ n) :
    BD.t e ^ n * x ∈ ACBD p := by
  rw [← Nat.sub_add_cancel le, pow_add, mul_assoc]
  exact mul_mem (pow_mem (ACBD.t_mem e) _) hx

open MvPolynomial in
lemma eval_bound {i : Type} (f : MvPolynomial i qbar) (N : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (ι : qbar →+* Qpbar p) (e : BasisTate p) (x : i → BD p),
      (∀ j, BD.t e ^ N * x j ∈ ACBD p) →
      BD.t e ^ M * eval₂Hom ((algebraMap _ _).comp ι) x f ∈ ACBD p := by
  induction f using induction_on with
  | C a =>
    refine Eventually.of_forall fun _ =>
      (ACBD.eventually_ι_mem a).mono fun p hp ι e x _ => ?_
    rw [eval₂Hom_C]
    exact mul_mem (pow_mem (ACBD.t_mem e) _) (hp ι)
  | add f g hf hg =>
    filter_upwards [hf, hg] with _ a b
    filter_upwards [a,b] with p a b ι e x hx
    rw [map_add,mul_add]
    exact add_mem (a ι e x hx) (b ι e x hx)
  | mul_X f j hf =>
    obtain ⟨M,h⟩ := hf.exists
    filter_upwards [eventually_ge_atTop (M+N)] with _ le
    filter_upwards [h] with p a ι e x hx
    apply ac_mono _ le
    rw [map_mul,pow_add,mul_mul_mul_comm]
    exact mul_mem (a ι e x hx) (by simpa using hx j)

open MvPolynomial in
lemma DualBasis.eval (D : DualBasis c) (hc : c.Isogeny ℂ) (ι : qbar →+* Qpbar p)
    {x} (hx : x ∈ c.H.pts (BD p)) (i) :
    eval₂Hom ((incB).comp ι) (glEntries (c.q x)) (D.poly i) =
      dualTest D.d (x * gm incB (gm ι D.basis)) i := by
  have hom := hc.toIsHom.of_injective _ (pEmbed p ι).injective
  apply (pEmbed p ι).injective
  rw [← RingHom.comp_apply,comp_eval₂Hom,
    show (pEmbed p ι).comp ((incB).comp ι) = algebraMap qbar ℂ from RingHom.ext (pEmbed_alg p ι)]
  rw [show (fun i => pEmbed p ι (glEntries (c.q x) i)) =
    glEntries (gm (pEmbed p ι) (c.q x)) from (glEntries_map _ _).symm]
  rw [← hom.q_map _ hx, ← aeval_eq_eval₂Hom, D.descends (c.H.map_mem _ hx),
    dualTest_map, map_mul, pEmbed_gl]

lemma DualBasis.bound (D : DualBasis c) (hc : c.Isogeny ℂ) (N : ℕ) :
    ∃ M : ℕ, ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (ι : qbar →+* Qpbar p) (e : BasisTate p) (x), x ∈ c.H.pts (BD p) →
      Scaled (ACBD p) (BD.t e ^ N) (c.q x) →
      ∀ i, BD.t e ^ M * dualTest D.d
        (x * gm (algebraMap _ _) (gm ι D.basis)) i ∈ ACBD p := by
  obtain ⟨M,h⟩ := (eventually_all.mpr fun i => eval_bound (D.poly i) N).exists
  refine ⟨M,(eventually_all.mpr h).mono fun p hp ι e x hx scale i => ?_⟩
  rw [← D.eval hc ι hx]
  exact hp i ι e _ scale

lemma of_ac {x} (hx : x ∈ ACBD p) : x ∈ BC p := by
  obtain ⟨a,rfl⟩ := hx
  exact BC.toBD_mem _

lemma primes_tendsto : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸
    (Function.Injective.tendsto_cofinite (fun _ _ h => Subtype.ext h))

lemma enhance_dual {i : Type} [Fintype i] (enh : IntegralEnhancement)
    (M d L : ℕ) (hd : 0 < d) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (e : BasisTate p) (x y : i → BD p),
      (∀ j, x j ∈ enlarge (BS p)) →
      (∀ j, y j ∈ enlarge (BS p)) →
      (∀ j, BD.t e ^ M * x j ^ d ∈ ACBD p) →
      (∀ j, BD.t e ^ M * y j ^ d ∈ ACBD p) →
      (∀ j k, BD.t e ^ M * (x j * y k) ∈ ACBD p) →
      ∑ j, x j * y j = 1 →
      ∀ j, x j ∈ BC p ∧ BD.t e ^ (M+1) * x j ∈ BD.jetInt p L := by
  filter_upwards [primes_tendsto.eventually (enh (M+M) d L hd)] with p h
  intro e x y sx sy px py prod eq j
  have ac (a : BD p) (ha : BD.t e ^ M * a ^ d ∈ ACBD p) :
      (BD.t e ^ M * a) ^ d ∈ ACBD p := by
    rw [mul_pow, ← pow_mul]
    exact ac_mono ha (Nat.le_mul_of_pos_right _ hd)
  have mem (a : BD p) (sa : a ∈ enlarge (BS p))
      (pa : BD.t e ^ M * a ^ d ∈ ACBD p) : BD.t e ^ M * a ∈ enlarge (BC p) :=
    mem_enlarge_BC (mul_mem (le_enlarge _ (BC_le_BS (pow_mem (BC.t_mem e) _))) sa)
      hd.ne' (le_enlarge _ (of_ac (ac a pa)))
  have sum : ∑ k, BD.t e ^ M * x k * (BD.t e ^ M * y k) = BD.t e ^ (M+M) :=
    calc
      _ = ∑ k, BD.t e ^ (M+M) * (x k * y k) :=
        Finset.sum_congr rfl fun _ _ => by rw [mul_mul_mul_comm,pow_add]
      _ = _ := by rw [← Finset.mul_sum, eq, mul_one]
  obtain ⟨b,c⟩ := h e _ _
    (fun k => mem _ (sx k) (px k)) (fun k => mem _ (sy k) (py k)) sum
    (fun k => ac _ (px k)) (fun k => ac _ (py k)) (fun k l => by
      rw [mul_mul_mul_comm, ← pow_add]; exact ac_mono (prod k l) (Nat.le_add_right ..)) j
  rw [pow_succ', mul_assoc]
  refine ⟨?_,c⟩
  have := mul_mem (pow_mem (BC.t_inv_mem e) M) b
  rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (BD.t_ne e))] at this

lemma enhance_matrix (enh : IntegralEnhancement)
    (M d L : ℕ) (hd : 0 < d) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (e : BasisTate p) (x : GL n (BD p)),
      GLIn (enlarge (BS p)) x →
      (∀ j, BD.t e ^ M * dualTest d x j ∈ ACBD p) →
      GLIn (BC p) x ∧ Scaled (BD.jetInt p L) (BD.t e ^ (M+1)) x := by
  filter_upwards [enhance_dual (i := n) enh M d L hd] with p h e x hx test
  have sum (j) : ∑ i, (x⁻¹).val j i * x.val i j = 1 := by
    rw [← Matrix.mul_apply,Units.inv_mul,one_apply_eq]
  have a j := h e _ _ (fun i => hx.1 i j) (hx.2 j)
    (fun i => test (j,.inl (false,i))) (fun i => test (j,.inl (true,i)))
    (fun i k => test (j,.inr (i,k))) (by
      rw [← sum j]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..)
  have b j := h e _ _ (hx.2 j) (fun i => hx.1 i j)
    (fun i => test (j,.inl (true,i))) (fun i => test (j,.inl (false,i)))
    (fun i k => by rw [mul_comm ((x⁻¹).val _ _)]; exact test (j,.inr (k,i))) (sum j)
  refine ⟨⟨fun i j => (a j i).1, fun j i => (b j i).1⟩, ?_⟩
  rintro ⟨_ | _,i,j⟩
  · exact (a j i).2
  · exact (b i j).2

lemma ac_const (A : GL n qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p,
      Scaled (ACBD p) 1 (gm (algebraMap _ _) (gm ι A)) := by
  filter_upwards [eventually_all.mpr fun i => ACBD.eventually_ι_mem (glEntries A i)]
    with p h ι i
  rw [one_mul, glEntries_map, glEntries_map]
  exact h i ι

lemma enhance_lift (enh : IntegralEnhancement) (hc : c.GenericGood) (N : ℕ) :
    ∃ M : ℕ, ∀ L : ℕ, ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (e : BasisTate p) (x), x ∈ c.H.pts (BD p) →
      GLIn (enlarge (BS p)) x →
      Scaled (ACBD p) (BD.t e ^ N) (c.q x) →
      GLIn (BC p) x ∧ Scaled (BD.jetInt p L) (BD.t e ^ M) x := by
  obtain ⟨D⟩ := exists_dual hc
  obtain ⟨M,bound⟩ := D.bound hc.good.iso N
  refine ⟨M+1, fun L => ?_⟩
  filter_upwards [bound, enhance_matrix (n := Fin c.m) enh M D.d L D.pos, ac_const D.basis]
    with p test mat basis e x hx sx scale
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let A := gm (algebraMap _ (BD p)) (gm ι D.basis)
  have ha (i) : glEntries A i ∈ ACBD p := by
    simpa only [one_mul] using basis ι i
  have ma : GLIn (BC p) A :=
    ⟨fun i j => of_ac (ha (false,i,j)), fun i j => of_ac (ha (true,i,j))⟩
  have ja : Scaled (BD.jetInt p L) 1 A := by
    intro i
    obtain ⟨a,eq⟩ := ha i
    rw [one_mul,← eq]
    exact BD.jetInt_ac a
  obtain ⟨m,j⟩ := mat e (x * A)
    (sx.mul (ma.mono (BC_le_BS.trans (le_enlarge _)))) (test ι e x hx scale)
  rw [← mul_inv_cancel_right x A, ← mul_one (BD.t e ^ (M+1))]
  exact ⟨m.mul ma.inv,j.mul ja.inv⟩

lemma ac_Z {Y : Sys K n} (h : ACGood Y) (z : GL n qbar) :
    ∃ N : ℕ, ∀ᶠ p : Nat.Primes in cofinite,
      ∀ ι : qbar →+* Qpbar p, ∃ e : BasisTate p,
        Scaled (ACBD p) (BD.t e ^ N) (Z Y z ι) := by
  obtain ⟨N,b,h⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [ac_const z, primes_tendsto.eventually (eventually_gt_atTop b)]
    with p a hp ι
  obtain ⟨e,sc⟩ := h p hp ι
  refine ⟨e,?_⟩
  rw [← mul_one (BD.t e ^ N)]
  exact (Scaled.inv sc).mul (a ι)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
