module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Shield

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Iris.Burst

/-! Transmission through aligned screens. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
open scoped Ac

open Filter Pane
open scoped ENNReal Topology
variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

variable {s : Scope μ Ω}

private lemma hook {a : Chamber s d} {c : Clock} {j : ℚ} (l : a.Lit c j) :
    a.cabin.Hooks c s j (a.high j) := by
  obtain ⟨_,_,h⟩ := l.horn
  exact h.mono fun t ht m => (ht m).high

private lemma through [g.U.CI] (w : Iris s) (hc : w.c.Valid) (hj : 0 < w.j)
    {a z : Chamber s d} {f : Mor a.Y z.Y}
    (la : ∀ b ∈ Set.Ioc 0 w.j, a.Lit w.c b)
    (lz : ∀ b ∈ Set.Ioc 0 w.j, z.Lit w.c b)
    (hf : ∀ b ∈ Set.Ioc 0 w.j, a.Sends z b f)
    (ha : w.Clear a) :
    ∃ u, w.Ray a z f u := by
  have hj' : w.j ∈ Set.Ioc 0 w.j := ⟨hj, le_rfl⟩
  obtain ⟨u,e⟩ := Cabin.exists_echo ha.lit.iso (lz _ hj').iso f
  have r : a.prism.Lease z.prism Ω w.j u :=
    Prism.lease (s := s) hc hj (fun _ h => (la _ h).fenced) (fun _ h => (lz _ h).fenced)
      (fun _ h => e.pledge (hf _ h).base (hook (la _ h)) (hook (lz _ h)) (hf _ h).high)
  refine ⟨u, ha, e, ?_, ?_, ?_⟩
  · rw [w.push_cut]
    exact (s.covers_iff ..).mp ((hf _ hj').low w.k)
  · rw [w.push_cut]
    exact w.mono (Eventually.of_forall fun _ => r.base)
  · rw [w.push_cut]
    exact w.mono (Eventually.of_forall fun t => r.bar hj (w.grid.fits _)
      (s.cell_le _) le_rfl le_rfl)

public theorem ringShieldProof : Shield where
  one := by
    intro I g d ci A _ μ Ω s c hc j hj q grid k ε hε ι _ a z f lit zl plays zp sends fills src wit
    let w : Iris s := ⟨k,c,j,q,grid⟩
    have ca : ∀ i, w.Clear (a i) := by
      intro i
      have l := lit i j ⟨hj,le_rfl⟩
      exact ⟨⟨l.fenced.toBuilt, plays i⟩,l⟩
    have l := zl j ⟨hj,le_rfl⟩
    have cz : w.Clear z := ⟨⟨l.fenced.toBuilt,zp⟩,l⟩
    choose u r using fun i => through w hc hj (lit i) zl (sends i) (ca i)
    exact Iris.burst r fills cz hε src wit

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
