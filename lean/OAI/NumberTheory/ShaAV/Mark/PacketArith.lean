module

public import OAI.NumberTheory.ShaAV.Mark.Packet
public import OAI.NumberTheory.ShaAV.Inf.ActEval

/-! ## Galois action on packets -/

public section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

variable [NNData]
variable {X : AV} {K : Amb} {L : ℕ}

lemma jet_act (hK : X.Defined K) (hArc : (X.param.arc 0).Rat K)
    {z : X} (hz : X.Rat K z) (i : X.ι) {g : AutC} (hg : Fixes g K)
    {f f' : X → ℂ} (h : ∀ x, f' (X.act g x) = g (f x)) :
    jet X z i L f' = MvPowerSeries.map (g : ℂ →+* ℂ) (jet X z i L f) := by
  unfold jet
  nth_rw 1 [← hArc.act hg]
  apply PV.Inf.act_eval _ (hK hg).toStable
  intro y
  have : z + X.act g y = X.act g (z + y) := by rw [(hK hg).act_add, hz.act hg]
  rw [this, h, (hK hg).coord_act, map_div₀, map_pow]

lemma jet_mem (hK : X.Defined K) (hArc : (X.param.arc 0).Rat K)
    {z : X} (hz : X.Rat K z) (i : X.ι)
    {f : X → ℂ} (hf : Covariant X.act K f) :
    ∀ d, coeff d (jet X z i L f) ∈ K :=
  PV.Inf.coeff_mem_iff_fixed.mpr fun g hg => (jet_act hK hArc hz i hg (hf g hg)).symm

lemma Setup.galois {p : Nat.Primes} {e : Pad p} {m : ℕ} {ι : Type} [Fintype ι]
    {z : ι → X} {i : ι → X.ι} (S : Setup X e K m L z i)
    (hArc : (X.param.arc 0).Rat K)
    {b : ι → MvPowerSeries (Fin X.g) ℂ}
    (hb : ∀ a d, coeff d (b a) ∈ K)
    {g : AutC} (hg : Fixes g K)
    {r : Row X L} (hr : S.system r = packet X m b) :
    S.system (g ∘ r) = packet X m b := by
  rw [S.system_eq] at hr ⊢
  intro a d hd
  rw [jet_act S.defined hArc (S.rat a) _ hg (rowForm_act X L (S.defined hg) r),
    coeff_map, hr a d hd]
  exact hg _ (hb a d)

end SAV.Mark
