module

public import OAI.NumberTheory.Langlands.RootsBase
public import OAI.NumberTheory.Langlands.WDSize
public import OAI.NumberTheory.Langlands.WeilDegree.Degree
public import OAI.NumberTheory.Langlands.Jordan.SemisimpleAt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.Langlands.FRep.Order
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Jordan.NullityOp
import OAI.NumberTheory.Langlands.Jordan.Nullity

/-!
# Edge-bound property
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Single

open WeilDegree FRep Jordan

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  {k : Type} [Field k] [CharZero k]

public structure Bound (R : FRep k W) (β : ℝ) : Prop where
  roots (g : W) (hg : 0 < deg g) (x : k) (hx : x ∈ R.roots g) :
    IsIntegral ℤ x ∧ AllNormLe x ((q W : ℝ) ^ ((deg g : ℝ) * β))
  semi (g : W) (hg : 0 < deg g) (x : k) (hx : HasAllNorm x ((q W : ℝ) ^ ((deg g : ℝ) * β))) :
    SemisimpleAt (R.ρ g) x

variable {R S : FRep k W} {β : ℝ}

public theorem Bound.of_embeds (e : R.Embeds S) (h : Bound S β) : Bound R β where
  roots g hg x hx := h.roots g hg x (Multiset.mem_of_le (e.roots_le g) hx)
  semi g hg x hx := by
    obtain ⟨f,i⟩ := e
    exact SemisimpleAt.of_injective f.toLinearMap (f.isIntertwining _ _ g) i (h.semi g hg x hx)

public theorem Bound.iso (e : R.Iso S) (h : Bound R β) : Bound S β :=
  h.of_embeds e.symm.embeds

public theorem Bound.prod (r : Bound R β) (s : Bound S β) : Bound (R.prod S) β where
  roots g hg x hx := by
    rw [roots_prod,Multiset.mem_add] at hx
    exact hx.elim (r.roots g hg x) (s.roots g hg x)
  semi g hg x hx := by
    rw [semisimpleAt_iff_nullity,ρ_prod,nullity_prodMap,nullity_prodMap]

    exact add_le_add ((semisimpleAt_iff_nullity ..).mp (r.semi g hg x hx))
      ((semisimpleAt_iff_nullity ..).mp (s.semi g hg x hx))

public theorem Bound.comp (r : Bound R β) {W' : Type}
    [Group W'] [TopologicalSpace W'] [WeilDegree W'] (f : W' →* W) (hf : Compatible f) :
    Bound (R.comp f) β := by
  have eq (g : W') :
      (q W' : ℝ)^((deg g : ℝ)*β) = (q W : ℝ)^((deg (f g) : ℝ)*β) := by
    rw [hf.deg_eq,hf.q_eq]
    push_cast
    rw [mul_assoc,Real.rpow_mul (by positivity : 0 ≤ (q W : ℝ)), Real.rpow_natCast]
  constructor
  · intro g hg x hx
    rw [eq]
    exact r.roots _ ((hf.deg_pos _).mpr hg) x hx
  · intro g hg x hx
    rw [eq] at hx
    exact r.semi _ ((hf.deg_pos _).mpr hg) x hx

public theorem Bound.empty [IsAlgClosed k] (d : R.dim = 0) : Bound R β := by
  have no (g : W) (x : k) : x ∉ R.roots g := by
    simp [Multiset.card_eq_zero.mp ((R.card_roots g).trans d)]
  exact ⟨fun g _ x hx => (no g x hx).elim,
    fun g _ x _ => semisimpleAt_of_notMem _ _ (no g x)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Single
