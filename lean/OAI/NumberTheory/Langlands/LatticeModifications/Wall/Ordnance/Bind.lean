module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Schedule

/-!
# Bindings between leaves
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

open Lab
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

def Bind (f : Chord A σ B τ) (u : A.Leaf σ) (v : B.Leaf τ) :=
  ∃ i : u.val.Leg v.val f.call f.width,
    f.Reserved u.book v.book i.map ∧
    i.hom.script u.script = v.script

def Quote.Leg.after {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)} {r : A.Call → B.Call → Prop}
    {x : A.Quote σ} {y : B.Quote τ} (j : x.Leg y r f) {z : A.Quote σ}
    (i : z.Leg x Eq LinearMap.id) : z.Leg y r f where
  map := j.map.comp i.map
  base := by
    change j.map.base.comp i.map.base = _
    rw [j.base,i.base,LinearMap.comp_id]
  good := j.good.comp i.good
  lit := j.lit.comp i.lit i.good
  run := by
    intro c d hc hd cd D
    exact (j.run hc hd cd _).trans (i.run hc hc rfl D)

lemma Bind.after {f : Chord A σ B τ} {u v w}
    (q : Bind f v w) (p : Bind (.refl A σ) u v) : Bind f u w := by
  obtain ⟨i,hi,e⟩ := p
  obtain ⟨j,hj,d⟩ := q
  have h : (j.after i).hom = j.hom.comp i.hom :=
    j.good.deskHom_comp i.good _ _
  refine ⟨j.after i,hj.after hi,?_⟩
  rw [h,Desk.Hom.script_comp,e,d]


set_option backward.isDefEq.respectTransparency.types false in
lemma Duet.of_bind {f : Chord A σ B ρ} {g : Chord B τ B ρ}
    {b : B.ChartBook ρ} {m : Interval} {u v x y}
    (d : Duet b (.refl ..) (.refl ..) m x y)
    (p : Bind f u x) (q : Bind g v y) :
    Duet b f g m u v := by
  obtain ⟨z,h,i,j,hi,hj,d⟩ := d
  obtain ⟨l,hl,e⟩ := p
  obtain ⟨r,hr,g⟩ := q
  refine ⟨z,h,l.thenEq i,r.thenEq j,hl.thenEq hi,hr.thenEq hj,?_⟩
  rwa [l.hom_thenEq,r.hom_thenEq,Desk.Hom.script_comp,Desk.Hom.script_comp,e,g]

lemma Leaf.Mix.of_bind {b : B.ChartBook ρ} {u v w x y z} {a}
    (d : Mix b x y a z)
    (p : Bind (.refl ..) u x)
    (q : Bind (.refl ..) v y)
    (s : Bind (.refl ..) w z) :
    Mix b u v a w := by
  obtain ⟨t,h,i,j,k,hi,hj,hk,d⟩ := d
  dsimp only [Bind,Chord.refl,Chord.plain] at p q s
  obtain ⟨l,hl,e⟩ := p
  obtain ⟨m,hm,f⟩ := q
  obtain ⟨r,hr,g⟩ := s
  refine ⟨t,h,l.thenEq i,m.thenEq j,r.thenEq k,
    hl.thenEq hi,hm.thenEq hj,hr.thenEq hk,?_⟩
  rwa [l.hom_thenEq,m.hom_thenEq,r.hom_thenEq,
    Desk.Hom.script_comp,Desk.Hom.script_comp,Desk.Hom.script_comp,e,f,g]

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
