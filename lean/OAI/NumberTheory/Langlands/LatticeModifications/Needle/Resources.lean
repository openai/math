module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Transfer
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Shop.Alignment
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Machine

/-!
# Activating the split mechanism
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}
variable {ρ : K → ℝ} {t : Request m}

variable {B : Bench} {H : Heart} {e : B.Eye H} {G : TFun K B.N} {g : Chart m G}

private lemma common (shop : Shop e G ρ) (r : Platen m) (g : Chart m G) (F : Badges) :
    ∃ E, ρ E = 1 ∧
      ∀ c : Cell Badge, c.Fits F → Plated e ((r.select g).test c ▷ₐ G E) := by
  obtain ⟨E,w,p⟩ := shop.align (fun a : ↥F.powerset × F.powerset.powerset =>
    (r.select g).test ⟨a.1,a.2⟩)
  exact ⟨E,w,fun c k =>
    p (⟨c.A,Finset.mem_powerset.mpr k.sub⟩, ⟨c.G,Finset.mem_powerset.mpr k.grains⟩)⟩

theorem funded (shop : Shop e G ρ)
    (good : t.Good ρ) (g : Chart m G)
    (mv : m.Valid t.stock) (ml : m.Light ρ t.stock) :
    ∃ r, Award ρ t r ∧ ∀ c : Cell Badge, c.Fits t.stock → ¬ c.G ⊆ t.old →
      Plated e ((r.select g).test c) := by
  have gauge := gauge_of_shop shop
  obtain ⟨r,a⟩ := initial good mv ml gauge
  obtain ⟨E,w,p⟩ := common shop r g t.stock
  obtain ⟨r',a',h⟩ := inflate mv good.subset gauge a E w
  exact ⟨r',a',fun c k d => (h _ k.grains d).transfers (p _ k)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
