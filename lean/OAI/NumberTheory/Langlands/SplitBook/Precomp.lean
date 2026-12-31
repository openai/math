module

public import OAI.NumberTheory.Langlands.VReg

/-!
# Precompose SplitBook with a ring homomorphism
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.SplitBook

variable {R T F S : Type*} [NonUnitalRing R] [NonUnitalRing T]
  [FunLike F T R] [NonUnitalRingHomClass F T R] [Dist S] [Zero S]
  (P : SplitBook R S) (f : F)

/-- Pull a reading back along a ring homomorphism. -/
def precomp : SplitBook T S where
  pos x := P.pos (f x)
  neg x := P.neg (f x)
  rk x := P.rk (f x)
  pos_norm hx := P.pos_norm (hx.map f)
  neg_norm hx := P.neg_norm (hx.map f)
  rk_add hp hq hpq hqp := by
    rw [map_add]
    exact P.rk_add (hp.map f) (hq.map f) (by rw [← map_mul, hpq, map_zero])
      (by rw [← map_mul, hqp, map_zero])
  dual_pair h k := P.dual_pair (by rw [← map_mul, ← map_mul, h]) (by rw [← map_mul, ← map_mul, k])
  disj_pair hx hy h := P.disj_pair (hx.map f) (hy.map f) (by rw [← map_mul, h, map_zero])
  pos_le_pair hx hy hz h k := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := k
    exact P.pos_le_pair (hx.map f) (hy.map f) (hz.map f) ⟨f a, by rw [← map_mul, ha]⟩
      ⟨f b, by rw [← map_mul, hb]⟩
  neg_le_pair hx hy hz h k := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := k
    exact P.neg_le_pair (hx.map f) (hy.map f) (hz.map f) ⟨f a, by rw [← map_mul, ha]⟩
      ⟨f b, by rw [← map_mul, hb]⟩

lemma precomp_pos (x) : (P.precomp f).pos x = P.pos (f x) := rfl

lemma precomp_neg (x) : (P.precomp f).neg x = P.neg (f x) := rfl

lemma precomp_rk (x) : (P.precomp f).rk x = P.rk (f x) := rfl

end OAI.NumberTheory.Langlands.SplitBook
