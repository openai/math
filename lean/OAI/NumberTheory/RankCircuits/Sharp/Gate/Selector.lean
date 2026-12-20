module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Width
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.SmallSelector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Encoder Real NumberField

variable {K : Type} [Field K]

/-- Constant for selectors and cuts. -/
structure Fuel (z : Zoom K) (C : ℝ) : Prop where
  big : 1 ≤ C
  digits : ∃ D : ℝ, 1 ≤ D ∧ 1000000 + D ≤ C ∧ Digitizes z 1000000 D

lemma fuel_supply (h : DigitSupply) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K],
      (∀ σ : Arch K, Fuel (.focus σ) C) ∧
      (∃ D, Fuel (.wide (K := K)) D) := by
  obtain ⟨C,hC,h⟩ := h 1000000 (by cash)
  refine ⟨1000000+C, by cash, ?_⟩
  intro K _ _ _ _
  obtain ⟨hf,D,hD,hw⟩ := h K
  exact ⟨fun σ => ⟨by cash,C,hC,le_rfl,hf σ⟩,1000000+D,by cash,D,hD,le_rfl,hw⟩

namespace Game

variable (G : Game K) [G.Live] {z : Zoom K} {C g a b : ℝ} {x y : G.Signal}

/-- One cut. -/
theorem take (hf : Fuel z C) (hg : 32 ≤ g)
    (hx : Width z a x) (l : Line) (t : ℝ) :
    G.Get g (fun U =>
      ∃ v : G.Signal, Width z (a+C*g) v ∧
        ∀ w ∈ U, w.Take l t x v) := by
  obtain ⟨D,hD,hC,dig⟩ := hf.digits
  obtain ⟨_,d,dx⟩ := hx.digits dig
  have hi i : 1 ≤ g + d.cost i := by cash [d.nonneg i]
  refine (Get.fraction d.total (fun i =>
    G.take_int (hi i) ((d.small x i).mono (by cash [hi i])) l t)).map ?_
  intro U h
  choose v hv hc using h
  refine ⟨∑ i, d.coeff i • v i,
    (d.combine (32*g) (fun i => ((hv i).width z).mono (by cash [d.nonneg i]))).mono (by cash),
    ?_⟩
  intro w hw p
  conv_rhs => rw [←dx]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [hc i w hw p]

/-- Binary selector. -/
theorem selector (hf : Fuel z C) {d : Knife} (hg : 32 ≤ g)
    (hd : exp (-g) ≤ d.eta) (hx : Width z a x) (hy : Width z b y) :
    G.Get g (fun U =>
      ∃ v : G.Signal, Width z (a+b+C*g) v ∧
        ∀ w ∈ U, d.Cuts (w.e x) (w.e y) (w.e v)) := by
  obtain ⟨D,hD,hC,dig⟩ := hf.digits
  obtain ⟨_,e,ex⟩ := hx.digits dig
  obtain ⟨_,f,fy⟩ := hy.digits dig
  have sm i j : g ≤ g + e.cost i + f.cost j := by cash [e.nonneg i,f.nonneg j]
  refine (Get.fraction e.total (fun i =>
    Get.fraction f.total (fun j =>
      Knife.small (G := G) (hg.trans (sm i j))
        ((exp_le_exp.mpr (neg_le_neg (sm i j))).trans hd)
        ((e.small x i).mono (by cash [sm i j]))
        ((f.small y j).mono (by cash [sm i j]))))).map ?_
  intro U h
  choose v hv hc using h
  refine ⟨∑ i, e.coeff i • ∑ j, f.coeff j • v i j, ?_, ?_⟩
  · exact (e.combine (D+b+1000000*g) (fun i =>
      (f.combine (1000000*(g+e.cost i))
        (fun j => ((hv i j).width z).mono (by cash))).mono (by cash))).mono (by cash)
  · intro w hw
    rw [← ex, ← fy]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    exact Knife.Cuts.sum (fun i j => hc i j w hw) _ _

end Game

end OAI.NumberTheory.RankCircuits.Sharp
