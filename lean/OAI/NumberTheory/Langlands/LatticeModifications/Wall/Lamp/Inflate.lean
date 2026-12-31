module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Incline

/-!
# Inflation from initial square through all cofinal cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Mint Portico Filter
variable {R : Roster} [ReelBase R] {S S' : Shape R}
  {A : Ordnance S} {B : Ordnance S'}
  {O : Layer S}
  {M : Model O A.T} {U : Space R.k} {src : U ⟶ M.space}
  {τ : Type} {E : A.Edition τ}
  {a b : ℕ} {q r : Eon} {h : q.Valid S' a} {h' : r.Valid S b}
  {i : R.I} {α β : Type} [Finite α] [Finite β]
  {N : Node R.k} {z : Street E (h'.reed i β) N}
  {P : Arch M (.plain S' q.l) B.T src} {c : N.Roof (h.node i α)}

omit [Finite β] in
lemma feet [SmithAPI R] (hold : P.Holds A.N B.N) (valid : M.Valid)
    {j : z.cells} {V : Space R.k} {v : V ⟶ (z.val j).M.space}
    {t : Shift (z.val j).M v M src}
    (g : (P.preArch t).Glaze (h.layer i α))
    {f} (u : GD.Map ((z.val j).M.foyer v) c.domain.gd f)
    (hi : Together (u.trans c.forget.map)
      (((P.preArch t).roof.forget).trans (z.win j).map))
    (lo : Together (u.trans c.leg.map)
      (g.map.trans (h.reed i α).openDry_equivariant.map))
    (stay : ∀ k (m : (z.val j).Arrow (z.val k)), m.layer = .refl _ →
      Together (m.transplant.map.trans (z.win j).map) (z.win k).map)
    (Y : B.Cell (h.layer i α)) : ∀ᶠ k in z.soon, Foot z P c k Y := by
  obtain ⟨Z,l,e,lift⟩ := g.castCell
    (hold.pre t valid (z.val j).nice.toValid (z.val j).loose) Y
  apply (z.above Z).mono
  rintro k ⟨r,e'⟩
  let m := l.trans r
  have em : m.layer = .refl _ := by
    rw [Cell.Arrow.layer_trans,e,e']
    rfl
  let s := shiftPB _ t.cover m.map m.unit m.equivariant
  obtain ⟨Q,fired⟩ := lift r s rfl
  refine ⟨_,_,Q,⟨s.trans t,fired.reflectsShift⟩,_,s.spMap.trans u, ?_, ?_⟩
  · refine (hi.pre s.spMap).trans ?_
    refine (s.gate_together.post (z.win j).map).trans ?_
    exact (stay k m em).pre Q.roof.forget
  · refine (lo.pre s.spMap).trans ?_
    have back : Together Q.topMap (s.spMap.trans g.map) := ⟨fired.top,fired.topMap⟩
    exact back.symm.post (h.reed i α).openDry_equivariant.map
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
