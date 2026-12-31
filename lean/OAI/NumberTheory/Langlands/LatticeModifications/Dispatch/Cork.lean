module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brine
public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Spicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Cellar
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Bubble
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Shells

/-!
Spicy supply.

In addition to unary menu, the base fees are invariant
because crown location depends on (strings and Stone label)
modulo marking.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

open Wall
attribute [local instance 2000] Rise.sceneSMul

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q}

open MulOpposite

private lemma loc_eq {g : Rise l Unit} {z : g.Tags}
    {D : Diadem g} (k : Crown D) (hz : D.Fits z)
    (x y : g.Sites z) (j : (l.roster Unit).JAll)
    (str : Rise.strings g.base y = j⁻¹ • Rise.strings g.base x)
    (lbl : g.stone z y = op j • g.stone z x) :
    k.loc z x = k.loc z y := by
  apply Bunker.Site.ext
  funext i
  apply LinearMap.ext
  intro v
  change k.fee i.1 i.2 v _ = k.fee i.1 i.2 v _
  erw [k.fee_read hz, k.fee_read hz, str, Model.read_smul,
    lbl, op_inv, inv_smul_smul]

lemma slide_fixed [HaveLocale] {g : Rise l Unit} {z : g.Tags}
    {D : Diadem g} (k : Crown D) (hz : D.Fits z)
    (x y : (g.solo z).Pair) (h : Bay.Slide _ x y) :
    k.province.site _ x = k.province.site _ y := by
  obtain ⟨j,v,rfl⟩ := h
  rw [k.province_site,k.province_site]
  apply loc_eq k hz _ _ (fun _ => j)
  · exact rfl
  · exact diagram_window l x.label (fun _ => j) v

theorem cork [HaveLocale] (l : S.Scope q) [BrineAPI l] : Spicy l :=
  cellar (bubble l) slide_fixed

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
