module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Announce
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Telephone
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Swap.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.OldStock
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Resources

/-!
# Replacing and repairing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}
variable {ρ : K → ℝ} {t : Request m}

variable {B : Bench} {H : Heart} {e : B.Eye H} {G : TFun K B.N} {g : Chart m G}

private lemma make {r : Platen m} (a : Award ρ t r)
    (modern : ∀ c : Cell Badge, c.Fits t.stock → ¬ c.G ⊆ t.old →
      Plated e ((r.select g).test c))
    (gv : g.Valid t.stock) (gs : g.weave.Sharp e.toll t.stock) (c : Cell Badge) :
    ∃ s, c.Fits t.stock → Plate e ((r.select g).test c) s ∧
      (c.G ⊆ t.old → ArrowEq s.up (g.weave.inc c) ∧ ArrowEq s.down (g.weave.retract c)) := by
  by_cases b : c.Fits t.stock
  · by_cases k : c.G ⊆ t.old
    · have z j (hj : j ∈ c.G) : (r.select g).e c.G j = aid _ := by
        change G.map _ = _
        erw [a.noTest b.grains hj (k hj), AF.map_aid]
        rfl
      obtain ⟨s,p,eq⟩ := oldPlate (w := g.weave) z
        ((a.keeps.here g).cell c k) gv.signed gs b
      exact ⟨_,fun _ => ⟨p,fun _ => eq⟩⟩
    obtain ⟨s,p⟩ := modern c b k
    exact ⟨_,fun _ => ⟨p,fun h => (k h).elim⟩⟩
  exact ⟨.full _,fun h => (b h).elim⟩

private lemma same {r : Repair g} (a : Award ρ t r.platen)
    (again : r.Again t.stock t.old)
    (F) (sub : F ⊆ t.stock) (old : F.powerset ⊆ t.old) :
    Weave.Same F r.weave g.weave := by
  have fits {c : Cell Badge} (k : c.Fits F) : c.Fits t.stock :=
    ⟨k.sub.trans sub,k.grains.trans (Finset.powerset_mono.mpr sub),k.apart⟩
  exact ⟨.refl _ _,(a.keeps.here g).carrier.mono old,
    fun k => again.inc (fits k) (k.grains.trans old),
    fun k => again.retract (fits k) (k.grains.trans old)⟩

theorem replace (shop : Shop e G ρ)
    (good : t.Good ρ) (mv : m.Valid t.stock) (ml : m.Light ρ t.stock)
    (gv : g.Valid t.stock) (gs : g.weave.Sharp e.toll t.stock) :
    ∃ r : Repair g, Replaced e ρ t r := by
  obtain ⟨r,a,f⟩ := funded shop good g mv ml
  obtain ⟨q,u,k⟩ := served a.good a.valid gv
  choose slice h using make a f gv gs
  let z : Repair g := ⟨r.toSwap,r.key,slice⟩
  have again : z.Again t.stock t.old :=
    ⟨fun b o => ((h _ b).2 o).1,fun b o => ((h _ b).2 o).2⟩
  exact ⟨z,stamp a q u k (fun c b => (h c b).1) again (same a again) shop⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
