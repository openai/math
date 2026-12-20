/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Degree
public import OAI.NumberTheory.RankCircuits.WFlags.Pass
public import OAI.NumberTheory.RankCircuits.SQ.Passage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096


namespace Square.Curve.Bundle
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X : C.Obj} {X' : HPrime → H.Obj} (a : W.Bundle X X')

lemma ceiling_of_bound [C.Compact] (hg : g ≤ G)
    (v : g.Mod a.vol) {b : ℝˢ} (m : g.Mod b)
    (h : ∀ U, (a.d U : ℝˢ) ≤ₐ[g.v] b) :
    Ceiling g (fun U => a.d U) where
  le := hg
  legal_f := by have : Legal X' := a.legal_hot; legal
  top := v
  bot := by simp; rtrop
  roof := ⟨G.res b + 1, by rtrop, fun U => by rtrop [h U]⟩

end Square.Curve.Bundle

namespace SQ
open Square

variable {z : Station} {g : Scale} {s : Slot} {x : ℝˢ}

lemma Fixture.ceiling_base (a : Fixture z)
    (hg : g ≤ z.u) (hs : s.Mod g) (hx : g.Mod x) :
    Ceiling g (fun U => (z.slot s x a.base).d U) := by
  have s' : s.Mod z.u := by trop
  have x' : z.u.Mod x := by trop
  apply Curve.Bundle.ceiling_of_bound _ (by trop)
    _ (b := a.tax s + max x 0 * s.nu) (by trop)
  · intro U; rtrop [a.base_upper s' x' U]
  · rtrop [a.base_vol_lower (s:=s) (by trop) x',a.base_vol_upper s' x']


lemma Setup.ceiling_body [Passage] (k : Setup z)
    (hg : g ≤ k.f) (hs : s.Good g) (hx : g.Mod x) :
    Ceiling g (fun U => (k.body s x).d U) := by
  have s' : s.Good k.f := by trop
  have x' : k.f.Mod x := by trop
  apply Curve.Bundle.ceiling_of_bound _ (by trop)
    _ (b := k.tax s + max x 0 * s.nu) (by trop)
  · intro U; rtrop [k.body_upper s' x' U]
  · rtrop [k.body_vol_lower s' x',k.body_vol_upper s' x']

end SQ
end OAI.NumberTheory.RankCircuits
