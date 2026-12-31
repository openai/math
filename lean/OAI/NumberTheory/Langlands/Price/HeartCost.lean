module

public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.CompleteDef
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.AFExact

/-!
# Cone costs of arrows in the heart
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.Price

open scoped Ac

variable {C : TriCat.{0}} {P : Price C} {p : ℝ}

lemma cost_heart_factor {X Y I K Q : P.heart p}
    {k : Mor K X} {e : Mor X I} {m : Mor I Y} {q : Mor Y Q}
    (he : ShortExactA k e) (hm : ShortExactA m q) :
    P.cost (e ≫ₐ m).unheart = P.mass K.val + P.mass Q.val := by
  rw [Mor.unheart_seq]
  obtain ⟨S, _, t⟩ := C.cone e.unheart
  obtain ⟨Z, _, u⟩ := C.cone (e.unheart ≫ m.unheart)
  have s := (Cuts.shortExact_iff.mp he).susp t
  have w : P.IsCut (p + 1) S Z Q.val :=
    ⟨P.high_shift s K.prop.1 le_rfl, Q.prop.2, t.oct_ext (Cuts.shortExact_iff.mp hm) u⟩
  rw [P.cost_eq u, P.mass_split w, P.mass_susp s]

lemma cost_heart {X Y : P.heart p} (f : Mor X Y) :
    P.cost f.unheart = P.mass f.ker.obj.val + P.mass f.range.quot.val := by
  simpa only [Mor.factor_incl] using cost_heart_factor f.short_factor f.range.short

variable {A : Ac} [Abel A] {F : AF A (P.heart p)} {X Y : A}

lemma cost_heart_map (hF : F.Exact) (f : Mor X Y) :
    P.cost (F.map f).unheart = P.mass (F f.ker.obj).val + P.mass (F f.range.quot).val := by
  simpa only [← F.map_seq, Mor.factor_incl] using
    cost_heart_factor (hF f.short_factor) (hF f.range.short)

lemma cost_heart_len (hF : F.Exact) (ℓ : Length A ℝ) (hm : ∀ X, P.mass (F X).val = ℓ X)
    (f : Mor X Y) :
    P.cost (F.map f).unheart = ℓ X - ℓ Y + 2 * ℓ f.range.quot := by
  rw [cost_heart_map hF, hm, hm]
  linarith only [ℓ.add f.short_factor, ℓ.add f.range.short]

end OAI.NumberTheory.Langlands.Price
