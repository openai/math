module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grove.Fits.SeedSize
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-! # Clip vertices have uniformly bounded rows -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

open Supply Filter

variable {I J : Type} {M : Machine J} {S : I → Type} {p : ∀ i, S i → J}
    {U : UFrame I} {c : Clippings U M p} {D : Type}

theorem Valid.fits (h : c.Valid) [AddCommGroup D] (eff : D → Prop) (F : Face)
    (x : (c.grove.seeds eff).Obj) :
    ∃ n, ∀ᶠ i in U.f, ∀ ok,
      (c.row i).grove.Fits F n ((c.lift eff i).obj x ok) := by
  let y : c.Clip := x.1
  obtain ⟨b,hb⟩ := y.grown.bound
  obtain ⟨w,hw⟩ := (Set.finite_range (fun j : F => |y.grain.width j|)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (max b (w : ℝ))
  obtain ⟨bb,ww⟩ := max_lt_iff.mp hn
  have lt : w < n := by exact_mod_cast ww
  have marg : ∀ᶠ i in U.f, ∀ j : F, |y.width i j| < n :=
    eventually_all.mpr (fun j =>
      (tendsto_pi_nhds.mp (h.tendsto y.grown y.eligible) j).abs.eventually
        (gt_mem_nhds (lt_of_le_of_lt (hw ⟨j,rfl⟩) lt)))
  use n
  filter_upwards [marg, y.eligible, (h.ae _).mp hb] with i hi v r ok
  refine ⟨fun j => (hi j).le, lt_of_le_of_lt
    (le_of_tendsto (v.parcel x.2).tends ?_) bb⟩
  exact r.mono fun j hh => (Grain.weight_box _ _).trans_le hh

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings
