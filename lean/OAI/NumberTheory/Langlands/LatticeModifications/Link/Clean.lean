module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Resonance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till

/-!
# Monetary parameters at the resolution step
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Insertion

variable {J C A I Z : Type*} [Fintype A]

namespace Dialect

variable (D : Dialect J C A I)


variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [LinearOrder I]

structure Clean (m : Bean Z (Option A) I) (P u : ℝ) : Prop extends D.Fit where
  cash : D.Cashy
  unit : Fintype.card J * D.σ = 1
  rat : Till.Cash u
  trial : m.Trial D.T D.ε P u
  rank : D.d + 1 = m.F.r + Fintype.card (Option A)

end Dialect

def marks {B : Type*} (m : Bean Z B I) (u : ℝ) (z : Z) : B → I → ℝ :=
  fun v i => m.x z v i / u

lemma marks_between {B : Type*} (m : Bean Z B I) {u} (hu : 0 < u) (z) :
    m.Between z u (marks m u z) :=
  fun v i => let e := div_mul_cancel₀ (m.x z v i) hu.ne'; ⟨v,v,e.ge,e.le⟩

namespace Dialect.Clean
variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [LinearOrder I]
    [Nonempty C] [Fintype I] [Nonempty I]
    {D : Dialect J C A I} {m : Bean Z (Option A) I} {P u}
    (c : D.Clean m P u) (law : m.Law)
include c law

omit [LinearOrder J] [LinearOrder C] [Nonempty C] [Fintype I] [Nonempty I] in
lemma test (z : Z) :
    D.Test m.F m.K (marks m u z) (m.ready D.T P u z) :=
  ⟨c.small_,c.rank,law.test c.trial (marks_between m c.trial.money z)⟩

lemma ready [Nonempty J] {b z} (hit : D.Hit b (marks m u z)) :
    ∃ n, m.F.dim n = 0 ∧ 0 < m.reach z n ∧ m.ready D.T P u z n (m.F.idx n) := by
  have t := c.test law z
  obtain ⟨n,nd,r,_⟩ := t.forest.maximal (t.full hit)
  exact ⟨n,nd,(mul_pos (mul_pos (c.trial.K_pos.trans c.trial.prec)
    (c.trial.hier.pos ..)) c.trial.money).trans_le (r none),r⟩

end Dialect.Clean
end OAI.NumberTheory.Langlands.LatticeModifications.Link
