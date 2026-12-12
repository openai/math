module

public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic volumes

The group-theoretic primitive roots label generic connected components of
the full-level modular curve in characteristic zero. On integral models
we also use the closure `Vol` of the primitive roots in μₙ. Statements on
all rings (even those of bad residue characteristic) have short proofs
by reduction to the universal primitive root over ℤ.

The `(ℤ/n)×`-action on `Vol` is written as scalar action; units act as
**exponents**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Polynomial

/-- A volume of level n (point of the closure of the primitive roots). -/
@[ext]
structure Vol (n : ℕ) (R : Type*) [CommRing R] where
  val : R
  root : (cyclotomic n R).IsRoot val

/-- Ring of the closure of the primitive roots. -/
abbrev Cyclo (n : ℕ) := AdjoinRoot (cyclotomic n ℤ)

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {n m k : ℕ}

namespace Vol

def map (f : R →+* S) (z : Vol n R) : Vol n S :=
  ⟨f z.val, by simpa [map_cyclotomic] using z.root.map (f := f)⟩

@[simp] lemma val_map (f : R →+* S) (z : Vol n R) : (z.map f).val = f z.val := rfl
@[simp] lemma map_id (z : Vol n R) : z.map (.id _) = z := rfl
lemma map_map (f : R →+* S) (g : S →+* T) (z : Vol n R) :
    (z.map f).map g = z.map (g.comp f) := rfl

def univ (n : ℕ) : Vol n (Cyclo n) where
  val := AdjoinRoot.root _
  root := by
    rw [IsRoot, ← map_cyclotomic n (AdjoinRoot.of (cyclotomic n ℤ)),
      eval_map, AdjoinRoot.eval₂_root]

def lift (z : Vol n R) : Cyclo n →+* R :=
  AdjoinRoot.lift (Int.castRingHom _) z.val (by
    rw [← eval_map, map_cyclotomic]; exact z.root)

@[simp] lemma lift_val (z : Vol n R) : z.lift (univ n).val = z.val :=
  AdjoinRoot.lift_root _

@[simp] lemma map_univ_lift (z : Vol n R) : (univ n).map z.lift = z := Vol.ext (lift_val z)

@[simp] lemma lift_map (z : Vol n R) (f : R →+* S) :
    (z.map f).lift = f.comp z.lift := by
  apply AdjoinRoot.ringHom_ext (Subsingleton.elim ..)
  change (z.map f).lift (univ n).val = (f.comp z.lift) (univ n).val
  rw [RingHom.comp_apply, lift_val, lift_val, val_map]

@[simp] lemma univ_lift : (univ n).lift = .id _ :=
  AdjoinRoot.ringHom_ext (Subsingleton.elim ..) (lift_val (univ n))

lemma prim [IsDomain R] [NeZero (n : R)] (z : Vol n R) :
    IsPrimitiveRoot z.val n :=
  isRoot_cyclotomic_iff.mp z.root

lemma pow_order (z : Vol n R) : z.val ^ n = 1 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  exact isRoot_of_unity_of_root_cyclotomic (n.mem_divisors_self hn.ne') z.root

end Vol

instance [NeZero n] : IsDomain (Cyclo n) :=
  AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible (NeZero.pos n)).prime

instance : Module.Finite ℤ (Cyclo n) :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic ..)).finite

instance : Module.Free ℤ (Cyclo n) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (cyclotomic.monic ..)).basis

instance [NeZero n] : CharZero (Cyclo n) := by
  let h : Function.Injective (algebraMap ℤ (Cyclo n)) :=
    FaithfulSMul.algebraMap_injective _ _
  constructor
  intro i j he
  exact_mod_cast h (a₁ := i) (a₂ := j) (by simpa)

namespace Vol

lemma pow_mod (z : Vol n R) (i : ℕ) : z.val ^ (i % n) = z.val ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i n]
  rw [pow_add, pow_mul, z.pow_order, one_pow, mul_one]

variable [NeZero n]

private lemma pow_root (h : m ∣ n) (z : Vol n R) (i : ℕ) (hi : i.Coprime m) :
    (cyclotomic m R).IsRoot ((z.val ^ (n / m)) ^ i) := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos h (NeZero.pos n)
  have h' := ((univ n).prim.pow (NeZero.pos n) (Nat.div_mul_cancel h).symm).pow_of_coprime i hi
  simpa only [map_pow, lift_val, map_cyclotomic] using
    (h'.isRoot_cyclotomic hm).map (f := z.lift)

/-- Reduce to a divisor by raising to the power n/m. -/
def reduce (h : m ∣ n) (z : Vol n R) : Vol m R :=
  ⟨z.val ^ (n / m), by simpa using z.pow_root h 1 (Nat.coprime_one_left m)⟩

@[simp] lemma val_reduce (h : m ∣ n) (z : Vol n R) :
    (z.reduce h).val = z.val ^ (n / m) := rfl

@[simp] lemma reduce_refl (z : Vol n R) : z.reduce (dvd_refl n) = z :=
  Vol.ext (by simp [Nat.div_self (NeZero.pos n)])

@[simp] lemma reduce_reduce [NeZero m] (z : Vol n R) (h : m ∣ n) (h' : k ∣ m) :
    (z.reduce h).reduce h' = z.reduce (h'.trans h) :=
  Vol.ext (by simp [← pow_mul, ← Nat.mul_div_assoc _ h', Nat.div_mul_cancel h])

lemma map_reduce (z : Vol n R) (h : m ∣ n) (f : R →+* S) :
    (z.reduce h).map f = (z.map f).reduce h :=
  Vol.ext (by simp)

instance : MulAction (ZMod n)ˣ (Vol n R) where
  smul a z := ⟨z.val ^ (a : ZMod n).val, by
    simpa [Nat.div_self (NeZero.pos n)] using
      z.pow_root (dvd_refl n) _ (ZMod.val_coe_unit_coprime a)⟩
  one_smul z := Vol.ext (by
    change z.val ^ (1 : ZMod n).val = _
    rw [ZMod.val_one_eq_one_mod, z.pow_mod, pow_one])
  mul_smul a b z := Vol.ext (by
    change z.val ^ (a.val * b.val).val = (z.val ^ b.val.val) ^ a.val.val
    rw [ZMod.val_mul, z.pow_mod, mul_comm, pow_mul])

lemma val_smul (a : (ZMod n)ˣ) (z : Vol n R) :
    (a • z).val = z.val ^ (a : ZMod n).val := rfl

lemma val_smul_of_eq (a : (ZMod n)ˣ) (z : Vol n R) (i : ℕ) (hi : (i : ZMod n) = a) :
    (a • z).val = z.val ^ i := by
  rw [val_smul, ← hi, ZMod.val_natCast, z.pow_mod]

lemma map_smul (a : (ZMod n)ˣ) (z : Vol n R) (f : R →+* S) :
    (a • z).map f = a • z.map f :=
  Vol.ext (by simp [val_smul])

lemma reduce_smul [NeZero m] (a : (ZMod n)ˣ) (z : Vol n R) (h : m ∣ n) :
    (a • z).reduce h = ZMod.unitsMap h a • z.reduce h := by
  apply Vol.ext
  rw [val_reduce, val_smul, val_smul_of_eq _ _ a.val.val, val_reduce,
    ← pow_mul, mul_comm, pow_mul]
  exact (ZMod.cast_eq_val _).symm

lemma bijective_smul [IsDomain R] [NeZero (n : R)] (z : Vol n R) :
    Function.Bijective (fun a : (ZMod n)ˣ => a • z) := by
  constructor
  · intro a b h
    apply Units.ext
    exact ZMod.val_injective _ <|
      z.prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (congrArg val h)
  · intro w
    obtain ⟨i, -, hi, e⟩ := z.prim.isPrimitiveRoot_iff.mp w.prim
    exact ⟨ZMod.unitOfCoprime i hi, Vol.ext ((z.val_smul_of_eq _ i rfl).trans e)⟩

end Vol

namespace Vol

instance [IsDomain R] : Finite (Vol n R) := by
  have := (Polynomial.finite_setOfPred_isRoot (cyclotomic_ne_zero n R)).to_subtype
  exact Finite.of_injective
    (fun z => (⟨z.val,z.root⟩ : {x | (cyclotomic n R).IsRoot x}))
    (fun _ _ h => Vol.ext (congrArg Subtype.val h))

variable [NeZero n]

instance {K : Type*} [Field K] [IsAlgClosed K] : Nonempty (Vol n K) :=
  let ⟨x,hx⟩ := IsAlgClosed.exists_root (cyclotomic n K) (by
    rw [degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne')
  ⟨⟨x,hx⟩⟩

private lemma cyclotomic_eq_aux [IsDomain R] [NeZero (n : R)] (z : Vol n R) :
    cyclotomic n R = ∏ a : (ZMod n)ˣ, (X - C (a • z).val) := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots z.prim]
  symm
  refine Finset.prod_bij (fun a _ => (a • z).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ => (mem_primitiveRoots (NeZero.pos n)).2 (Vol.prim _)
  · exact fun _ _ _ _ h => z.bijective_smul.1 (Vol.ext h)
  · intro x hx
    obtain ⟨a,ha⟩ := z.bijective_smul.2 ⟨x, isRoot_cyclotomic_iff.mpr
      ((mem_primitiveRoots (NeZero.pos n)).mp hx)⟩
    exact ⟨a, Finset.mem_univ _, congrArg val ha⟩

lemma cyclotomic_eq (z : Vol n R) :
    cyclotomic n R = ∏ a : (ZMod n)ˣ, (X - C (a • z).val) := by
  rw [← map_cyclotomic _ z.lift, cyclotomic_eq_aux (univ n), Polynomial.map_prod]
  simp [val_smul]

lemma exists_smul_eq [IsDomain R] (z z' : Vol n R) :
    ∃ a : (ZMod n)ˣ, a • z = z' := by
  have h := z'.root
  rw [IsRoot, z.cyclotomic_eq, eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a,-,ha⟩ := h
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at ha
  exact ⟨a, Vol.ext ha.symm⟩

lemma map_surjective [IsDomain S] [Nonempty (Vol n R)] (f : R →+* S) :
    Function.Surjective (map (n := n) f) := by
  intro z
  obtain ⟨w⟩ := ‹Nonempty (Vol n R)›
  obtain ⟨a,rfl⟩ := (w.map f).exists_smul_eq z
  exact ⟨a • w, map_smul ..⟩

lemma reduce_surjective [IsDomain R] [Nonempty (Vol n R)] (h : m ∣ n) :
    Function.Surjective (reduce (R := R) h) := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  intro z
  obtain ⟨w⟩ := ‹Nonempty (Vol n R)›
  obtain ⟨a,rfl⟩ := (w.reduce h).exists_smul_eq z
  obtain ⟨b,rfl⟩ := ZMod.unitsMap_surjective h a
  exact ⟨b • w, reduce_smul ..⟩

lemma map_injective [IsDomain R] [IsDomain S] [NeZero (n : S)] (f : R →+* S) :
    Function.Injective (map (n := n) f) := by
  intro z z' h
  obtain ⟨a,rfl⟩ := z.exists_smul_eq z'
  rw [map_smul] at h
  have : a = 1 := (z.map f).bijective_smul.1 (by simpa using h.symm)
  rw [this, one_smul]

lemma uniform_associated (z : Vol n R) :
    Associated ((1 - z.val) ^ n.totient) ((cyclotomic n R).eval 1) := by
  rw [z.cyclotomic_eq, eval_prod, ← ZMod.card_units_eq_totient, ← Finset.card_univ,
    ← Finset.prod_const]
  refine Associated.prod _ _ _ fun a _ => ?_
  simpa [val_smul] using
    (((univ n).prim.associated_sub_one_pow_sub_one_of_coprime
      (ZMod.val_coe_unit_coprime a)).neg_neg.map z.lift)

lemma uniform_prime_power {p : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (z : Vol (p ^ k) R) : Associated ((1 - z.val) ^ (p ^ k).totient) p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain k|k := k
  · contradiction
  simpa only [eval_one_cyclotomic_prime_pow] using z.uniform_associated

private lemma crt_witness (hn : n = m * k) (h : m.Coprime k) :
    ∃ a b : ℕ, n/m * a + n/k * b ≡ 1 [MOD n] := by
  have hm := left_ne_zero_of_mul (hn ▸ NeZero.ne n : m * k ≠ 0)
  have hk := right_ne_zero_of_mul (hn ▸ NeZero.ne n : m * k ≠ 0)
  rw [show n / m = k by simp [hn, hm], show n / k = m by simp [hn, hk]]
  obtain ⟨a,b,e⟩ : IsCoprime (k : ZMod n) m := by
    simpa using h.symm.isCoprime.map (Int.castRingHom (ZMod n))
  refine ⟨a.val,b.val, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  simpa [mul_comm] using e

private lemma join_pow (hm : m ∣ n) (hk : k ∣ n) {a b : ℕ}
    (h : n/m * a + n/k * b ≡ 1 [MOD n]) (z : Vol n R) :
    (z.reduce hm).val ^ a * (z.reduce hk).val ^ b = z.val := by
  rw [val_reduce, val_reduce, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_mod, h, pow_mod, pow_one]

omit [NeZero n] in
private lemma root_in_range {f : R →+* Cyclo n}
    (h : (univ n).val ∈ Set.range f) : Function.Surjective f := by
  let S := f.range
  let t : S := ⟨(univ n).val,h⟩
  let z : Vol n S := ⟨t, by
    have hx := (univ n).root
    change (cyclotomic _ _).IsRoot (S.subtype t) at hx
    rw [IsRoot, ← map_cyclotomic n S.subtype, eval_map,
      eval₂_at_apply, ← map_zero S.subtype] at hx
    exact Subtype.val_injective hx⟩
  intro x
  have e : S.subtype.comp z.lift = .id _ := by
    rw [← lift_map, show z.map S.subtype = univ n from rfl, univ_lift]
  rw [← RingHom.id_apply x, ← e]
  exact (z.lift x).property

end Vol

theorem finrank_cyclo : Module.finrank ℤ (Cyclo n) = n.totient :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic ..)).finrank.trans (natDegree_cyclotomic ..)

namespace Vol

open scoped TensorProduct

private def liftAlg [Algebra ℤ R] (z : Vol n R) : Cyclo n →ₐ[ℤ] R where
  __ := z.lift
  commutes' a := DFunLike.congr_fun
    (Subsingleton.elim (z.lift.comp (algebraMap ℤ (Cyclo n))) (algebraMap ℤ R)) a

@[local simp] private lemma liftAlg_apply [Algebra ℤ R] (z : Vol n R) (x : Cyclo n) :
    z.liftAlg x = z.lift x := rfl

/-- CRT decomposition by reducing the volume independently to two coprime
levels. Holds including at bad primes. -/
theorem crt [NeZero n] (hm : m ∣ n) (hk : k ∣ n)
    (hn : n = m * k) (h : m.Coprime k) :
    Function.Bijective (fun z : Vol n R => (z.reduce hm, z.reduce hk)) := by
  obtain ⟨a,b,e⟩ := crt_witness hn h
  constructor
  · intro z z' eq
    obtain ⟨em,ek⟩ := Prod.mk.inj eq
    apply Vol.ext
    refine (z.join_pow hm hk e).symm.trans ?_
    rw [em, ek, z'.join_pow hm hk e]
  let f : Cyclo m ⊗[ℤ] Cyclo k →ₐ[ℤ] Cyclo n :=
    Algebra.TensorProduct.lift ((univ n).reduce hm).liftAlg
      ((univ n).reduce hk).liftAlg fun _ _ => Commute.all ..
  have hf : Function.Bijective f := by
    apply OrzechProperty.bijective_of_surjective_of_finrank_le f.toLinearMap
    · refine root_in_range (f := f.toRingHom) ?_
      refine ⟨((univ m).val ^ a) ⊗ₜ ((univ k).val ^ b), ?_⟩
      simpa [f] using (univ n).join_pow hm hk e
    · rw [Module.finrank_tensorProduct, finrank_cyclo, finrank_cyclo,
        finrank_cyclo, hn, Nat.totient_mul h]
  rintro ⟨x,y⟩
  let g : Cyclo m ⊗[ℤ] Cyclo k →ₐ[ℤ] R :=
    Algebra.TensorProduct.lift x.liftAlg y.liftAlg fun _ _ => Commute.all ..
  let fg : Cyclo n →+* R := g.toRingHom.comp (AlgEquiv.ofBijective f hf).symm.toAlgHom.toRingHom
  have eq (i : Cyclo m) (j : Cyclo k) : fg (f (i ⊗ₜ j)) = g (i ⊗ₜ j) :=
    congrArg g ((AlgEquiv.ofBijective f hf).symm_apply_apply (i ⊗ₜ j))
  refine ⟨(univ n).map fg, ?_⟩
  simp only [← map_reduce]
  congr 1
  · exact Vol.ext <| by simpa [f,g] using eq (univ m).val 1
  · exact Vol.ext <| by simpa [f,g] using eq 1 (univ k).val

end Vol
end OAI.NumberTheory.Transcendence.Modularity.LLC
