module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalCongr

/-!
# Entry representations when the twist is zero
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Entry

variable {m : ℕ} (f : NF m)

lemma mk_zero_gl : (Entry.mk m 0 f).gl = f.gl := by
  change f.gl.twist (GLAd.detNegPow 0) = _
  rw [GLAd.detNegPow_zero, RepTwist.one]

lemma mk_zero_loc (q : Primes) :
    (Entry.mk m 0 f).loc q = f.loc q := by
  change GLq.twist (f.loc q) ((GLq.ν q)⁻¹ ^ 0) = _
  rw [pow_zero, GLq.twist_one_eq]


end Entry

end OAI.NumberTheory.Transcendence.Modularity
