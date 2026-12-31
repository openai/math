module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Luster
public import OAI.NumberTheory.Langlands.AG.Cup.Atom
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Asphalt

/-!
Raw weight formula determines the mass and is positive, by cup atom slicing.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open Langlands.AG Space


open Cup

section
variable {k : Type} [Field k] [ChartDimAPI k]
    {O X : Space k} {G : GD O} {f : X ⟶ O} {d : ℤ}

open GD in
lemma cart_closed (cx : Charted X) (cf : ClosedImm f) (s : G.Stable (Set.range (ptMap f))) (a : G.Airy) :
    Cart (G.restrictMap f) := by
  have h := pb.isPullback G.src f
  obtain ⟨t,ht⟩ := cf.exists_lift (a.base h cx).1.reduced (g:=pb.fst .. ≫ G.tgt)
    (by
      rintro _ ⟨z,rfl⟩
      rw [ptMap_comp, ← s _, ← ptMap_comp, h.w, ptMap_comp]
      exact ⟨_,rfl⟩)
  have := cf.mono
  refine isPullback_of_app (by ext; simp) ?_ ?_
  · rintro A x y (e : x.val = y.val) e'
    refine Restrict.Arrow.ext e' (app_injective f ?_) e
    exact x.edge.tgt.symm.trans (e ▸ y.edge.tgt)
  · intro A u v e
    obtain ⟨z,rfl,rfl⟩ := h.exists_app u v e
    exact ⟨⟨_, t.app z, _, e, congrArg (fun u => Space.Hom.app u z) ht.symm⟩,rfl,rfl⟩

lemma atom_piece (hx : Thin G d f) (r : G.Fresh) {p} (hp : p ∈ Atom.tops X d) :
    Thin G d (Atom.inc p ≫ f) ∧ IrreducibleSpace (Atom.obj p).Pt := by
  have c := cart_closed hx.charted hx.closed hx.stable r.toAiry
  have h := (Atom.mem_tops hx.charted hx.dim).1 hp
  have w := Atom.cart hx.charted hx.dim (c.fresh r) h
  exact ⟨⟨Atom.charted hx.charted _, Atom.dim hx.charted hx.dim _,
    (Atom.closed hx.charted _).comp hx.closed, (w.trans c).stable⟩,
    (whole_red hx.charted h).irred⟩

end

namespace Shape
variable {R : Roster} {S : Shape R} [S.OrbitLaw] [ChartDimAPI R.k]
    {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l}
    (hx : Thin (S.gd l) (S.overhead l) f)

include hx

omit [ChartDimAPI R.k] in
lemma pattern [IrreducibleSpace X.Pt] :
    ∃ x : X (baseAlg R.k), ∃ b : Badge S (baseAlg R.k), b.low l = f.app x := by
  obtain ⟨x,_⟩ := hx.charted.exists_ratPt isOpen_univ.isLocallyClosed Set.univ_nonempty
  obtain ⟨y,e⟩ := jet_surj (by exact_mod_cast NeZero.pos l) (f.app x)
  have w : (S.forget le_top).app (jet ⊤ y) = f.app x := by simpa [forgetJet] using e
  obtain ⟨b,hb⟩ := OrbitLaw.through hx.charted hx.dim hx.closed hx.stable x _ w
  exact ⟨x,b,by rw [Badge.low,hb,w]⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
    [ECyAPI R.k]

lemma pattern_unique {μ ν} (h : S.WeightSpec (l:=l) μ) (k : S.WeightSpec ν) (z) :
    μ.mass f z = ν.mass f z := by
  rw [← Atom.sum_parts hx.charted hx.dim z, map_sum,map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hy,ir⟩ := atom_piece hx h.valid.fresh hp
  have cp := Atom.closed hx.charted p
  obtain ⟨x,b,e⟩ := pattern hy
  rw [h.valid.push hx _ cp hy,k.valid.push hx _ cp hy,h.formula hy ir x b e,k.formula hy ir x b e]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
