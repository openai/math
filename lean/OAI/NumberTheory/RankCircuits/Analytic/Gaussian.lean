module

public import OAI.NumberTheory.RankCircuits.Analytic.Certificate

/-! Proof of the Gaussian marker interface from the pressure API, given a degree-one place. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real NumberField DeskTheory DeskTheory.Coupon

variable {K F : Type} [Field K] [Field F]

lemma spread {I L M : Type} (ι : K →+* F) (v : FinPlace F)
    (ρ : 𝓞 K →+* ZMod v.1.val)
    (hr : ∀ x : 𝓞 K, ‖v.2 (ι x) - (ρ x).val‖ < 1)
    (s : I → Finset (L → 𝓞 K))
    (hs : ∀ i, HR.Balanced (fun x : s i ↦ HR.reads ρ x.val))
    (z : I → L → M → 𝓞 K) :
    Spread v (port (s := s) ι z) := by
  refine ⟨fun x p ↦ ρ (reading z p.1 p.2 x), fun p x ↦ hr (reading z p.1 p.2 x),
    HR.Balanced.card ?_⟩
  intro b
  choose e he using fun i ↦ hs i (fun l ↦ b (i,l))
  refine ⟨Equiv.prodCongr (Equiv.refl M) (Equiv.piCongrRight e), ?_⟩
  intro x
  funext ⟨i,l⟩
  change ρ (z i l x.1 + (e i (x.2 i)).val l) = ρ (z i l x.1 + (x.2 i).val l) + b (i,l)
  rw [map_add, map_add, add_assoc]
  exact congrArg (ρ (z i l x.1) + ·) (congrFun (he i (x.2 i)) l)

variable [NumberField F] {S : Scene}

theorem gaussian_of_place (P : Setup F S) [Sensors P]
    (v : FinPlace F) (r : 𝓞 F →+* ZMod v.1.val)
    (hr : ∀ x : 𝓞 F, ‖v.2 x - (r x).val‖ < 1) :
    Gaussian P := by
  constructor
  intro K _ _ ι
  let ρ := r.comp (RingOfIntegers.mapRingHom ι)
  refine ⟨2 * (HR.rad K + v.1.val), by cash [HR.rad_pos K], ?_⟩
  intro I L _ _ b w g hb hg hsym hd hw
  choose s ha hs using fun i ↦ HR.exists_alphabet ρ (w i) (g i) (hg i) (hd i) (fun σ ↦ by
    cash [hw i σ, add_one_le_exp (w i - g i σ)])
  refine ⟨s, ha, ?_⟩
  intro M _ _ z
  have ne (i) : Nonempty ↥(s i) := (ha i).nonempty.to_subtype
  have hp := v.1.property.two_le
  have spread' := spread ι v ρ (fun x ↦ hr (RingOfIntegers.mapRingHom ι x)) s hs z
  obtain ⟨x,hx⟩ := Sensors.marker (P := P) v (fun p ↦ b p.1) _
    (fun p ↦ by cash [hb p.1, (b p.1).pos]) spread'
  exact ⟨x, ok hx ha hg hsym⟩

end OAI.NumberTheory.RankCircuits.GScan
