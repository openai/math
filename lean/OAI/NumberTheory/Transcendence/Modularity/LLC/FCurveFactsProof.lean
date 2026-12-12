module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FCurveFacts
public import OAI.NumberTheory.Transcendence.Modularity.EC.KernelTheory
public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilTheory

public section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

private lemma nz (k : Type) [Field k] {q p : Nat.Primes}
    [CharP k q.val] (h : p ≠ q) : (p.val : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k q.val]
  exact fun hd => h.symm (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hd))

theorem CurveFacts.assemblyStep [EC.KernelTheory] [EC.WeilTheory] : CurveFacts where
  deg _ := EC.Hom.hasDegree_degree _
  det h _ f := EC.Hom.det_tate f (nz _ h)
  dvd_away h _ _ f := (EC.KernelTheory.law _).divisible f (nz _ h)
  dvd_here ss f := (EC.KernelTheory.charLaw _ _).divisible_ss f ss

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
