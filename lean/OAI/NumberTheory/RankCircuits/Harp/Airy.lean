/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Cache
public import OAI.NumberTheory.RankCircuits.Harp.Flaw
public import OAI.NumberTheory.RankCircuits.Spectral.Mist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Cache

open NSA Growth ScaleSeq EC Igneous

variable {E : Env} {I : Obj.{0}} {D : ℕˢ}
open Pattern

lemma draw_mist [fin : HFinite I] (P : Pool E I) (v : Slant I) (L : Counts I)
    (p : Weight I) (le : ∀ i, p i ≤ depthN E)
    (small : ∀ b i, |(v b i : ℝˢ)| + 1 ≤ L i)
    (m : ℕˢ)
    (deep : ∀ i, 4 * ((hcard I * (L i : ℝˢ)^2 + 1) * m)
      ≤ 2 * (octave E (p i) : ℝˢ)^2)
    (lm : m ≤ limit D) :
    Buys (oneBook (tiltLine (P.rod v) ^ m))
      (pages (tileColor E) (cable 1 1 0 0) p P.root D 0)
      (pages (tileColor E) (cable 1 1 0 0) p P.root D m) := by
  have pos : 0 < primeBase E := by trop
  unfold pages
  standardize with fin le small deep lm pos
  let := Fintype.ofFinite I
  refine Spectral.Bank.mist ⟨Prod.fst,P.1,P.2⟩ v L p (by exact_mod_cast pos) le
    (fun b i => by exact_mod_cast small b i) m (fun i => ?_) lm
  unfold Spectral.Exterior.copies
  specialize deep i
  rw [Nat.card_eq_fintype_card] at deep
  exact_mod_cast deep

end OAI.NumberTheory.RankCircuits.Harp.Cache
