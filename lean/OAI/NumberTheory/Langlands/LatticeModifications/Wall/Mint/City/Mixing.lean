module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MixingAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Brittle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.FadesBlend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Predict

/-! # Mixing via a two-limb brake -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Node.Rive Counter Battalion

universe u

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} [C.Wealthy] [Finite σ] [C.Detects]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [GD.FloorAPI R.k]
  [BMLaws (Space R.k)] [CycleAPI R.k] [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]
  [EAPI R.k] [ChargeAPI R.k] [WK.StackAPI R.k]

set_option backward.isDefEq.respectTransparency.types false in
public lemma mixing_of (fr : Node.Sifting R.k R.p) {e} (rim : T.Rim e) : C.Mixing := by
  constructor
  intro a i₀ n x y z _ _ _ q hx hy hz he
  let i : C.Site := ⟨a,i₀⟩
  obtain ⟨k,g,t⟩ := frost rim fr i
  obtain ⟨u,x0,x1⟩ := hx.witness
  obtain ⟨v,y0,y1⟩ := hy.witness
  obtain ⟨w,z0,z1⟩ := hz.witness
  have e0 : EO.part n (EO.charge (u - (v + q • w))) = 0 := by simp [x1,y1,z1,he]

  suffices ∃ l, ∃ d : C.Road k l, l.Q.desk.Blend (d.script (g.script x))
      (d.script (g.script y)) q (d.script (g.script z)) by
    obtain ⟨l,d,h⟩ := this
    have h' : l.Q.desk.Blend ((d.comp g).script x)
        ((d.comp g).script y) q ((d.comp g).script z) := by
      simpa only [Move.comp_script]
    exact ⟨_,l.2,d.comp g,h'⟩
  refine (later_blend ?_).some
  intro d d' d'' _ _ _ a1 a2 a3
  apply Site.snap (t e0) (k.healthy.pixel d ⊓ k.healthy.pixel d' ⊓ k.healthy.pixel d'')
  intro z b
  rw [g.through, ← Node.Map.kPull_trans]
  simp only [map_sub,map_add,map_smul,Rat.cast_smul_eq_qsmul]
  have X := g.eye_matches x0
  have Y := g.eye_matches y0
  have Z := g.eye_matches z0
  exact (Site.entry X a1 (fun _ h => (b h).1.1)).sub
    ((Site.entry Y a2 (fun _ h => (b h).1.2)).add
      ((Site.entry Z a3 (fun _ h => (b h).2)).smul q))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
