module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Value
public import OAI.NumberTheory.RankCircuits.Place.Inertia

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}


lemma hasColor (ν : FinEmb K p) : Function.Surjective (PrismRaw.changeColor ν) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
  constructor
  · intro σ τ e
    exact AlgEquiv.ext (fun x => ν.injective (DFunLike.congr_fun e x))
  · rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    exact (Embeddings.card _ _).symm

lemma contact_one (P : WPrism ν J) (hu : Unram K p)
    (i : Node K J) (j : Shift J) {n : ℕ} (hn : 0 < n) (e : j.val = i.1.val + n)
    (hit : ∀ x : 𝓞 K, ‖ν x - color ν i x ^ (p.val ^ n)‖ < 1) :
    P.c (j,1) i = P.e j := by
  let τ := frobeniusAt ν ^ n * i.2
  have lt : i.1 < j := Subtype.coe_lt_coe.mp (by omega)
  have c : P.c i (j,τ) = P.e j := P.c_unram_lt hu lt n e i.2
  have pos : 0 < P.c i (j,τ) := c.symm ▸ P.e_pos j
  suffices τ = 1 by rw [P.c_symm, ← this]; exact c
  apply (unram_iff_inertia ν).mp hu
  have r (x : 𝓞 K) : ‖ν (τ x) - ν x‖ < 1 := by
    rw [← sub_add_sub_cancel (ν (τ x)) (color ν i x ^ (p.val ^ n)) (ν x)]
    apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
    apply max_lt
    · exact P.c_residue pos n e x (finEmb_norm_le_one (color ν i) x)
    · rw [norm_sub_rev]; exact hit x

  intro x hx
  have := padCongr_ext (w := padTwist ν τ) (n := 1) one_ne_zero
    (fun x => by rw [pow_one]; exact r x) x hx
  rwa [pow_one] at this
end OAI.NumberTheory.RankCircuits.WPrism
