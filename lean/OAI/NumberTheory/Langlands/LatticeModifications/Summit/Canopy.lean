module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Teller

/-!
# Zero-fee openings, locally uniformly
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open AG Wall Worth Filter _root_.Topology ClockData.PeakWidth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Mask S} (σ : Summit t Ω)

variable [Vent] [Roofs] [law : VentLaw]
include law

variable {σ}
  {offers : σ.O.Sale → Prop}

lemma Sound.bright_zero (h : σ.Sound) {j} (pj : 0 < j) :
    ∀ᶠ x in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ i, t.air.Bright (σ.hall i) x.1 x.2 0 := by
  filter_upwards [h.valid.air.light pj 0,
    tendsto_fst.eventually (eventually_ge_atTop t.fan.P)] with x light hn i
  exact (h.beacon hn i).bright (t.air.inks_zero _ _) (fun _ => (abs_zero (α := ℝ)).le) light

lemma Deals.openings (d : σ.Deals offers) (h : σ.Sound)
    {z} (hz : σ.O.wide z) {ε : ℝ} (pe : 0 < ε) :
    ∃ i, ∀ᶠ x in (atTop : Filter ℕ) ×ˢ 𝓝 z, ∀ a,
      t.air.Stocked (σ.hall i) x.1 (Ω ⊓ a) x.2 0 ((σ.O.gross z + ε) * mass Ω a) := by
  obtain ⟨i,G,_,near,b⟩ := d.ceiling hz _ pe
  refine ⟨i, ?_⟩
  have lim := ap.continuous_of_finiteDimensional.tendsto z
  have ev := (tendsto_id.prodMap lim).eventually
    (h.bright_zero (PeakRent.Wide.pos hz))
  filter_upwards [ev,tendsto_snd.eventually near,
    tendsto_fst.eventually (eventually_ge_atTop t.fan.P)] with x bright c hn a
  exact (b a).stocked hn c (bright i)

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
