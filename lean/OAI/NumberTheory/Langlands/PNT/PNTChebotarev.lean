module

public import OAI.NumberTheory.Langlands.PNT.IdealTheorem
public import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
Chebotarev PNT interface (fixed fields; unconditional).

`elementWeight g v` is the average over places above v of the indicator of
arithmetic Frobenius equal to g. `ElementModel s g w` allows omitting (or otherwise
modifying at) places over a finite exceptional set of rational primes, at ramified
places and at places of higher absolute degree.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.PNT

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K]

open Classical in
/-- Weight of `g` above `v`, i.e., the fraction of places above with that
arithmetic Frobenius. Even defined at ramified primes. -/
def elementWeight (g : Gal(K/F)) (v : FinPlace F) : ℝ :=
  (∑ u ∈ v.over (algebraMap F K), if u.arFrob F = g then (1 : ℝ) else 0) /
    (v.over (algebraMap F K)).card

/-- A weight like `elementWeight g` allowing exceptions. -/
structure ElementModel (s : Finset Nat.Primes) (g : Gal(K/F)) (w : FinPlace F → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ w v
  le_one : ∀ v, w v ≤ 1
  eq : ∀ v : FinPlace F, v.q = v.p.val → v.Unram K → v.p ∉ s →
    w v = elementWeight g v

lemma elementWeight_nonneg (g : Gal(K/F)) (v : FinPlace F) :
    0 ≤ elementWeight g v := by
  classical
  unfold elementWeight
  positivity

lemma elementWeight_le_one (g : Gal(K/F)) (v : FinPlace F) :
    elementWeight g v ≤ 1 := by
  classical
  unfold elementWeight
  apply (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans (div_self_le_one _)
  simpa using (Finset.sum_le_sum (s := v.over (algebraMap F K))
    (fun u _ => show (if u.arFrob F = g then (1 : ℝ) else 0) ≤ 1 by split <;> simp))

lemma elementModel (g : Gal(K/F)) : ElementModel ∅ g (elementWeight g) :=
  ⟨elementWeight_nonneg g, elementWeight_le_one g, fun _ _ _ _ => rfl⟩

end

/-- Chebotarev PNT as a proposition parametrized by a rate. -/
structure ChebotarevLaw (r : Rate) : Prop where
  model {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K]
    {s : Finset Nat.Primes} {g : Gal(K/F)} {w : FinPlace F → ℝ}
    (hw : ElementModel s g w) :
    HasPrimeLaw r (ideals F) w (Module.finrank F K : ℝ)⁻¹

/-- Chebotarev PNT for fixed number fields. -/
class Chebotarev : Prop extends IdealTheorem where
  standard : ChebotarevLaw .std

lemma ChebotarevLaw.element {r : Rate} (h : ChebotarevLaw r)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (g : Gal(K/F)) :
    HasPrimeLaw r (ideals F) (elementWeight g) (Module.finrank F K : ℝ)⁻¹ :=
  h.model (elementModel g)

end OAI.NumberTheory.Langlands.PNT
