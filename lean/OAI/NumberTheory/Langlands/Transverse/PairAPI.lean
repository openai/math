module

public import OAI.NumberTheory.Langlands.Transverse.Amplify
public import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Complementary transverse projections

Rows exhibit a biproduct decomposition, and each row has strong
projection quality. Consequence: the first projection is universally
transverse against flat cuts, hence by rank-nullity the second inclusion
is universally transverse to the complementary quotient.
-/

public section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac
open Filter

class PairAPI : Prop where
  pair {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    (h : Strong (len A)) {X Y Z : A} (he : len A X = len A Y + len A Z) :
    ∀ᶠ W in batteryFilter (len A),
      ∃ e : IsoA (X ⊗ₒ W) (bip (Y ⊗ₒ W) (Z ⊗ₒ W)),
        Projects (len A) (e.hom ≫ₐ bip.fst) (len A Y) 0 ∧
        Projects (len A) (e.hom ≫ₐ bip.snd) (len A Z) 0

theorem Projects.transverse {A : Ac.{0}} [Tensor A] {r : A → ℝ}
    {X Y W : A} {f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)} (hf : Projects r f (r Y) 0)
    (hw : r W = 1)
    {S : WireSys A} (hs : S.mass = r) {p : S.pred X} (hp : S.Flat p) :
    rk (S.map f (S.ten.cyl W p)) = min (rk p) (r Y) := by
  refine le_antisymm ?_ (by simpa only [hw,sub_zero,mul_one] using hf.image_flat hs hp)
  subst r
  have g := S.eval_mass.map_le f (S.ten.cyl W p)
  rw [S.eval_mass.cyl,hw,mul_one] at g
  exact le_min g ((S.rk_le_mass _).trans (by rw [S.mass_tensor,hw,mul_one]))

end OAI.NumberTheory.Langlands.Transverse
