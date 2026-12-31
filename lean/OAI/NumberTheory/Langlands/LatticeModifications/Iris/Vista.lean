module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Vista

PG country for one site, one pigment and chosen parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Worth

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S}


structure Vista (e : Eagle s Ω) where
  u : S.clock.Pigment → ℝ
  row : e.toAirspace.hill.Row
  cutoff : ℝ
  b : Bid

namespace Vista
variable {e : Eagle s Ω} (v : Vista e)

abbrev g : Country s.q.Pair (Mask S) :=
  e.toAirspace.hill.country (plaza _ e.P v.u) v.row v.cutoff v.b.c v.b.γ Ω

lemma area : v.g.area = Worth.mass Ω := by
  funext c
  change Hill.area (c ⊓ Ω) = _
  rw [inf_comm]; rfl

lemma dim : v.g.dim = S.clock.totalDim :=
  e.toAirspace.hill_dim

lemma factor : v.g.factor = S.clock.kappa 0 s.w :=
  e.toAirspace.hill_factor

lemma mass (c : Mask S) (a : ℝ) :
    v.g.mass c a = S.clock.kappa 0 s.w * Worth.mass Ω c * a^S.clock.totalDim := by
  rw [Country.mass,v.factor,v.area,v.dim]

lemma gross (he : e.Valid) (x : ℝ) :
    v.g.gross x = e.P.O.gross (x • v.u) := by
  change x ^ v.g.dim * e.P.O.gross v.u = _
  rw [v.dim, he.province.gross, he.province.gross, map_smul, ClockData.lenRR_smul]

lemma damage {b : Bid} (w : v.b.Weakens b)
    {δ : ℝ} (hd : δ ∈ Set.Ioc (0 : ℝ) 1) {c : Mask S} (hc : Hill.Narrow δ c) :
    v.g.spoil c (b.damage δ) :=
  ⟨δ,hd.1,hc,w.damage _ hd⟩

lemma mark (c : Mask S) (a t : ℝ) :
    v.g.mark c a t = link s (Ω ⊓ c) a t := by
  funext z
  have k : v.g.hit c t z ↔ ∃ g ∈ (Ω ⊓ c : Mask S), z.1.Link z.2 s.w t g := by
    rw [inf_comm]; exact e.toAirspace.hit _ _ _
  unfold Country.mark badge link
  split_ifs with h i i
  · rfl
  · exact (i (k.mp h)).elim
  · exact (h (k.mpr i)).elim
  · rfl

lemma paid {x : ℝ} {f} (h : v.g.paid x f) :
    ∃ a, e.P.O.Live (x • v.u) a ∧ here s e.P a = f := by
  obtain ⟨_,a,g,e,_⟩ := h
  exact ⟨_,g,e⟩

end Vista
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
