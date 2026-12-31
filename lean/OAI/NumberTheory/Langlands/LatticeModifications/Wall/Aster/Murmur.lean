module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.OnAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Airing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.CombBalance

/-!
# WK formulas for broadcasts with mixed-degree representatives
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Stars Ordnance Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} [ReelBase R]
  {i : R.I} {X : A.Rig} {s : Seat (rig X)} {j : ℕ}

/-- Broadcasting after sifting. -/
def Murmur (X : A.Rig) (s : Seat (rig X)) (j : ℕ) (w : Speech X s) (g : Ledger A i) :=
  ∀ᶠ t in atTop,
    Air X s (fun m => w (m.comp (Node.sift R.p j (X := s.node) t))) g

namespace Murmur

lemma sum {ι : Type*} [Fintype ι] {w : ι → Speech X s} {g : ι → Ledger A i}
    (a : ∀ k, Murmur X s j (w k) (g k)) :
    Murmur X s j (fun m => ∑ k, w k m) (∑ k, g k) := by
  filter_upwards [eventually_all.mpr a] with t e
  convert Air.sum e Finset.univ using 1
  funext; rw [Finset.sum_apply]

universe v

variable {σ : Type} [Finite σ] {d : Dial S σ} {r : List (deskAt d X).E}
  {p : (deskAt d X).desk.Poly} {g : Ledger A i}

theorem formula {ι : Type v} [Fintype ι]
    {x : ι → s.node.K} {c : ι → ℂ}
    (h : Murmur X s j (fun m => ∑ k, c k * m (x k)) g)
    (health : s.cap ⊆ X.heath i)
    (b : s.node.BalanceOn (deskAt d X).H j ((deskAt d X).whereAll r) x c p) :
    BroadcastFormula.{v} d X j r p g := by
  obtain ⟨t,a⟩ := h.exists
  exact ⟨s,ι,_,fun k => Node.sift R.p j (X := s.node) t (x k),c,health,a,b.sifted R.p t⟩

end Murmur

namespace Airing

variable [ScanAPI R] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  {m : Airing A} {α : (m.q.node i Unit).E} {g : Ledger A i}

/-- Airing on actual activation. -/
lemma Decodes.murmur (pay : m.Decodes j α g) {w} (h : m.Casts j α w)
    {u : m.Row → m.q.Sel i X Unit}
    (reads : ∀ k, (u k).Reads X.r.scan (m.q.yes.light i (m.dye k)))
    (le : ∀ k, cap (small X (u k)) ⊆ s.cap) :
    Murmur X s j (fun n => ∑ k, m.factor k * n ((bill s _ (le k)).kPull w)) g := by
  filter_upwards [pay h] with t e
  rw [← e]
  let v := Node.sift R.p j (X := m.q.node i Unit) t w
  have f k := (Air.hear (reads k) (le k) v).smul (m.factor k)
  convert Air.sum f Finset.univ using 1
  funext n
  simp only [v,Finset.sum_apply,Pi.smul_apply,Node.Map.kPull_sift]
  rfl

end Airing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
