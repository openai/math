module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Trace
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Root trace reduction
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


namespace Reduction

variable {R F K : Type} [CommRing R] [CommRing F] [CommRing K] [IsDomain K]
    (emb : R →+* F) (red : R →+* K)

private lemma shadow {α : Type} (n d : α → R) (x : α → F)
    (hx : ∀ i, emb (d i) * x i = emb (n i))
    (N D : K) (hD : D ≠ 0) (hn : ∀ i, red (n i) = N) (hd : ∀ i, red (d i) = D)
    (s : Finset α) :
    ∃ u v : R, red v ≠ 0 ∧
      emb v * ∑ i ∈ s, x i = emb u ∧ D * red u = red v * (s.card*N) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,v,nz,e,h⟩ := ih
    refine ⟨v*n i + d i*u,d i*v,by rw [map_mul,hd]; exact mul_ne_zero hD nz,?_,?_⟩
    · rw [map_mul,map_add,map_mul,map_mul, Finset.sum_insert hi, ← hx, ← e]
      ring
    · rw [map_add,map_mul,map_mul,map_mul,hd,hn,Finset.card_insert_of_notMem hi,Nat.cast_add,
        Nat.cast_one]
      linear_combination D * h

private lemma compare {α : Type} (inj : Function.Injective emb)
    (n d : α → R) (x : α → F)
    (hx : ∀ i, emb (d i) * x i = emb (n i))
    (N D : K) (hD : D ≠ 0) (hn : ∀ i, red (n i) = N) (hd : ∀ i, red (d i) = D)
    (s : Finset α) (hs : (s.card : K) = 0)
    {a : ℤ} {b c : F} {m p l q : R}
    (hb : emb p * b = emb m) (hc : emb q * c = emb l)
    (sum : a*b = c + ∑ i ∈ s, x i) :
    a*red m*red q = red l*red p := by
  obtain ⟨u,v,nz,e,h⟩ := shadow emb red n d x hx N D hD hn hd s
  have zero : red u = 0 := by simpa [hs,hD] using h
  have eq : v*(a*m*q) = v*(l*p) + u*p*q := by
    apply inj
    simp only [map_add,map_mul,map_intCast, ← hb, ← hc, ← e]
    linear_combination emb v * emb p * emb q * sum
  apply mul_left_cancel₀ nz
  simpa [zero] using congrArg red eq

open PowerSeries

private lemma residue (l : ℕ) [Fact l.Prime] :
    ∃ (K : Type) (_ : CommRing K), IsDomain K ∧ CharP K l ∧
      Nonempty (integralClosure ℤ ℂ →+* K) := by
  let p := RingHom.ker (Int.castRingHom (ZMod l))
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨q,hq,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := integralClosure ℤ ℂ) p (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (integralClosure ℤ ℂ))]
      exact bot_le)
  refine ⟨(integralClosure ℤ ℂ ⧸ q), inferInstance,inferInstance,⟨fun n => ?_⟩,
    ⟨Ideal.Quotient.mk _⟩⟩
  rw [← map_natCast (Ideal.Quotient.mk q), Ideal.Quotient.eq_zero_iff_mem,
    ← map_natCast (algebraMap ℤ (integralClosure ℤ ℂ)),
    ← Ideal.mem_comap]
  change (n : ℤ) ∈ q.under ℤ ↔ l ∣ n
  rw [e]
  change (Int.castRingHom (ZMod l)) _ = 0 ↔ _
  simp [CharP.cast_eq_zero_iff _ l]

private def plunge (R : Type) [CommRing R] : ZSer →+* PowerSeries R :=
  map (Int.castRingHom R)

omit [IsDomain K] in
private lemma map_plunge (r : R →+* K) (x : ZSer) :
    map r (plunge R x) = plunge K x := by
  ext; simp [plunge,coeff_map]

omit [IsDomain K] in
private lemma map_twist (r : R →+* K) (x : ZSer) (z : R) (j : ℕ) :
    map r (rescale (z^j) (plunge R x)) = rescale (r z ^ j) (plunge K x) := by
  rw [← map_plunge r x]
  ext; simp [coeff_map,coeff_rescale]

omit [IsDomain K] in
private lemma order_plunge (l : ℕ) [CharP K l] (x : ZSer) {n : ℕ} (hx : order x = ↑n)
    (hl : (coeff n x).natAbs < l) :
    order (plunge K x) = ↑n := by
  obtain ⟨nz,h⟩ := order_eq_nat.mp hx
  refine order_eq_nat.mpr ⟨?_,fun i hi => by simp [plunge,coeff_map,h i hi]⟩
  rw [plunge, coeff_map, Int.coe_castRingHom]
  intro e
  have dvd := (CharP.intCast_eq_zero_iff K l _).mp e
  exact hl.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz)
    (by simpa using Int.natAbs_dvd_natAbs.mpr dvd))

private lemma cross_orders {l r s : ℕ} (hl : 1 < l)
    (n d : PowerSeries K) (hn : order n = ↑r) (hd : order d = ↑s)
    (hl0 : l ≠ 0) (hll : l^2 ≠ 0) (a : ℤ)
    (eq : a * expand l hl0 n * expand (l^2) hll d =
      expand (l^2) hll n * expand l hl0 d) :
    r = s := by
  have e := congrArg order eq
  simp only [order_mul,order_expand,hn,hd,nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add] at e
  have ha : (a:K) ≠ 0 := by
    intro hz
    rw [← map_intCast (PowerSeries.C (R := K)),hz,map_zero,order_zero,top_add,top_add] at e
    exact (WithTop.coe_lt_top _).ne e.symm
  have oa : order (a:PowerSeries K) = ↑(0:ℕ) :=
    order_eq_nat.mpr (by simp [ha])
  rw [oa,Nat.cast_zero,zero_add, ← Nat.cast_add] at e
  have b := (ENat.natCast_inj.mp e)
  have pos : (l:ℤ) < l^2 := by exact_mod_cast (show l < l^2 by nlinarith)
  have t : (r:ℤ) = s := by
    have b' := congrArg (Nat.cast (R := ℤ)) b
    push_cast at b'
    apply mul_left_cancel₀ (sub_pos.mpr pos).ne'
    linear_combination -b'
  exact_mod_cast t

/-- A series fraction `n/d` satisfying the vertically differentiated
Hecke equation must have order zero (or be zero). -/
theorem orders (B : ℕ) (n d : ZSer) (g : Aff → QField)
    (nn : n ≠ 0) (dn : d ≠ 0)
    (eq : ∀ u : Aff, incl (u.sub (castS d)) * g u = incl (u.sub (castS n)))
    (tr : ∀ (l : ℕ) (hl : l.Prime), B < l → ∃ a : ℤ,
      a * g (Aff.dil l hl.ne_zero) =
        g (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)) +
          ∑ j ∈ Finset.range l, g (Aff.twist l hl.ne_zero j)) :
    order n = order d := by
  let r := (order n).toNat
  let s := (order d).toNat
  have hn : order n = ↑r := (coe_toNat_order nn).symm
  have hd : order d = ↑s := (coe_toNat_order dn).symm
  rw [hn,hd,ENat.natCast_inj]
  obtain ⟨l,large,hl⟩ := Nat.exists_infinite_primes
    (B + (coeff r n).natAbs + (coeff s d).natAbs + 1)
  obtain ⟨a,h⟩ := tr l hl (by omega)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨K,_,_,_,⟨red⟩⟩ := residue l
  have on := order_plunge (K := K) l n hn (by omega)
  have od := order_plunge (K := K) l d hd (by omega)
  have dne : plunge K d ≠ 0 :=
    order_finite_iff_ne_zero.mp (od.trans_lt (WithTop.coe_lt_top _))
  let T := integralClosure ℤ ℂ
  let i : T →+* ℂ := T.val.toRingHom
  let put := incl.comp (map i)
  have inj : Function.Injective put :=
    incl_injective.comp (map_injective _ Subtype.val_injective)
  let z : T := ⟨root l,IsIntegral.of_pow hl.pos
    (by rw [(primitive_root hl.ne_zero).pow_eq_one]; exact isIntegral_one)⟩
  have rz : red z = 1 := by
    apply frobenius_inj K l
    have zz : z^l = 1 := Subtype.ext (primitive_root hl.ne_zero).pow_eq_one
    rw [frobenius_def,map_one,← map_pow,zz,map_one]
  let tw x (j : ℕ) := rescale (z^j) (plunge T x)
  have twred x j : map red (tw x j) = plunge K x := by
    unfold tw
    rw [map_twist,rz,one_pow,rescale_one,RingHom.id_apply]
  have twput j : put (tw d j) * g (Aff.twist l hl.ne_zero j) = put (tw n j) := by
    have p := eq (Aff.twist l hl.ne_zero j)
    rw [Aff.sub_twist,Aff.sub_twist] at p
    unfold put tw
    rw [RingHom.comp_apply,RingHom.comp_apply,map_twist,map_twist]
    exact p
  have dil (m) (hm : m ≠ 0) :
      put (expand m hm (plunge T d)) * g (Aff.dil m hm) =
        put (expand m hm (plunge T n)) := by
    have p := eq (Aff.dil m hm)
    rw [Aff.sub_dil,Aff.sub_dil] at p
    unfold put
    rw [RingHom.comp_apply,RingHom.comp_apply,map_expand,map_expand,map_plunge,map_plunge]
    exact p
  have c := compare put (map red) inj (tw n) (tw d)
    (fun j => g (Aff.twist l hl.ne_zero j)) twput _ _ dne (twred n) (twred d)
    (Finset.range l) (by
      rw [Finset.card_range,← map_natCast (PowerSeries.C (R := K)),
        CharP.cast_eq_zero K l,map_zero])
    (dil l hl.ne_zero) (dil (l^2) (pow_ne_zero _ hl.ne_zero)) h
  rw [map_expand,map_expand,map_expand,map_expand,map_plunge,map_plunge] at c
  exact cross_orders hl.one_lt _ _ on od _ _ a c

end Reduction
end OAI.NumberTheory.RankCircuits.XL.Quasi
