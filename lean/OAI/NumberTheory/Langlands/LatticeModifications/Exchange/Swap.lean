module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square.SleeveTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.SwapMap

/-!
# Construction of a meromorphic swap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {x y : Step n E} {γ α : Tag p K}
  {X Y Z Y' : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}

variable {L : ℝ} (π : MerPin x γ α L) (ρ : MerPin y α γ L)

open Step

local notation "G" => Gauge.map (algebraMap B M)

namespace MerPin

private lemma regular (γ : Tag p K) : IsRegular γ.mer := by
  suffices h : IsLeftRegular γ.mer from
    ⟨h, fun {_ _} e => h ((mul_comm ..).trans (e.trans (mul_comm ..)))⟩
  intro a b he
  apply MF.ofWB_injective
  exact γ.mer_unit.mul_left_cancel (by
    simpa only [map_mul] using! congrArg MF.ofWB he)

include π in
lemma pairReg : PairReg γ.mer α.mer :=
  .of_lift (regular _) (regular _) π.dvd

def swapMap : SwapMap n p E K where
  front := G π.swivel * (x.diag γ.merZ)⁻¹
  right := 1
  back := y.diag α.merZ * (G ρ.swivel)⁻¹
  left := 1

lemma clean {f g : Gauge n E M} {b} (hf : f.Clean b) (hg : g.Clean b) :
    ((π.swapMap ρ).first f g).Clean (3*b+2*L) ∧ ((π.swapMap ρ).second f g).Clean (3*b+2*L) :=
  have hπ : (G π.swivel).Clean (2*L) := (Gauge.clean_ofWB_iff ..).mpr π.swivel_clean
  have hρ : (G ρ.swivel).Clean (2*L) := (Gauge.clean_ofWB_iff ..).mpr ρ.swivel_clean

  by
    simp only [SwapMap.first,SwapMap.second,swapMap,mul_one]
    exact ⟨(((hf.mul (hπ.mul (Gauge.clean_diag ..).inv)).mul hf.inv).mul hg).mono (by linarith),
      (((hg.mul ((Gauge.clean_diag ..).mul hρ.inv)).mul hg.inv).mul hf).mono (by linarith)⟩

variable [CompleteSpace K]

private lemma top {H : Type} [Group H] {f g x a : H} (h : f*x*a = g) (z : H) :
    f * (z * a) = f * (z*x⁻¹) * f⁻¹ * g := by
  rw [← h]; simp [mul_assoc]

private lemma bot {H : Type} [Group H] {f g x a : H} (h : f*x*a = g) (z y : H) :
    g * (y*z⁻¹) * g⁻¹ * f * x * (a*z) = g*y := by
  rw [mul_assoc _ f,← mul_assoc _ a,mul_assoc _ (f*x),h]
  simp [mul_assoc]

lemma sleeve {f g : Gauge n E M} (hf : x.Renders γ f X Y) (hg : y.Renders α g Y Z) :
    ∃ d : Square n E B,
      d.Sleeve x y γ.merZ α.merZ f g ((π.swapMap ρ).first f g) ((π.swapMap ρ).second f g) ∧
      d.Centered y π ∧ d.swap.Centered x ρ := by
  obtain ⟨a,ha⟩ := Coset.mk_eq_mk.mp (hf.dst.trans hg.src.symm)
  obtain ⟨b,hd⟩ := meromorphic x y π.pairReg a π.dvd ρ.dvd π.scale ρ.scale
  refine ⟨_,hd.sleeve' rfl rfl ha ?_ ?_,
    Square.centered _ π rfl, Square.swap_centered hd (regular _) ρ rfl⟩
  · simp only [SwapMap.first,swapMap,mul_one]
    rw [π.outer_fwd,map_mul]
    exact top ha _
  · simp only [SwapMap.second,swapMap,mul_one]
    rw [ρ.outer_rev,map_mul]
    exact bot ha _ _

lemma good : (π.swapMap ρ).Good x y γ α L where
  clean hf hg := π.clean ρ hf hg
  wraps hw hf hg := by
    obtain ⟨d,hd,hc,hs⟩ := π.sleeve ρ hf hg
    exact Square.transfer_wrap π.pairReg hd hc hs hw hf hg
  twin hf hg hx hy := by
    obtain ⟨d,hd,hc,hs⟩ := π.sleeve ρ hf hg
    obtain ⟨_,h₁,-⟩ := twin_iff.mp hx
    obtain ⟨_,h₂,-⟩ := twin_iff.mp hy
    obtain ⟨d',hd',hc',hs'⟩ := π.sleeve ρ (h₁.renders hf) (h₂.renders hg)
    exact Square.transfer_twin π.pairReg hd hc hs hd' hc' hs' hx hy

end MerPin

theorem swapAPI : SwapAPI where
  good x y _ _ _ _ hs hL := by
    obtain ⟨p⟩ := MerPin.of_separates x hs hL
    obtain ⟨q⟩ := MerPin.of_separates y hs.symm hL
    exact ⟨_,p.good q⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
