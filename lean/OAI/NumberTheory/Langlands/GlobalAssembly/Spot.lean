module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Book
public import OAI.NumberTheory.Langlands.GlobalAssembly.Square.SquareRelative

/-!
# The local ledger
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open CFT WeilAtlas

open LocalWeil

variable {F E : GObj} (a : Spot ℚ)

structure Stamp (i : Posn F) where
  funStamp : a.W → IdeleClass F
  continuous : Continuous funStamp
  mul {x y} : x ∈ overAt a.gal i → y ∈ overAt a.gal i →
    funStamp (x*y) = funStamp x * funStamp y
  law [LocalReciprocity] {b : Spot F} (s : Square a b i.toClosureHom) (y) :
    funStamp (s.incl y) = b.cl y

def stamp (i : Posn F) : Stamp a i := by
  refine Classical.choice ?_
  obtain ⟨c,⟨t⟩⟩ := a.extend i.toClosureHom
  let p := Function.extend t.incl c.cl (fun _ => 1)
  have op : IsOpenEmbedding t.incl := isOpenEmbedding_map ..
  have e (x) : p (t.incl x) = c.cl x := op.injective.extend_apply _ _ _
  refine ⟨⟨p,continuous_extend op c.cl.continuous _,?_,?_⟩⟩
  · intro x y hx hy
    obtain ⟨x,rfl⟩ := (t.mem _).mp hx
    obtain ⟨y,rfl⟩ := (t.mem _).mp hy
    rw [← map_mul,e,e,e,map_mul]
  · intro _ b s y
    obtain ⟨x,hx⟩ := (t.mem _).mp ((s.mem _).mpr ⟨y,rfl⟩)
    rw [← hx,e]
    exact t.independent s hx

@[expose] def Spot.ledger : Ledger a.W where
  gal := a.gal
  mark i := (stamp a i).funStamp
  continuous i := (stamp a i).continuous
  mul := (stamp a _).mul
  wants _ := True
  high _ := trivial

variable [LocalReciprocity]

theorem Spot.mark (i : Posn F) {b : Spot F} {r} (s : Square a b r) (e : r = i.toClosureHom) (x) :
    a.ledger.mark i (s.incl x) = b.cl x := by
  subst r
  exact (stamp a i).law s x

theorem Spot.coherent : a.ledger.Coherent := by
  intro F E i j _ _ g eq x hx
  subst j
  obtain ⟨b,⟨s⟩⟩ := a.extend i.toClosureHom
  obtain ⟨c,⟨t⟩⟩ := b.extend g.toClosureHom
  obtain ⟨y,rfl⟩ := ((t.comp s).mem _).mp hx
  rw [a.mark (g.comp i) (t.comp s) rfl,Square.incl_comp,a.mark i s rfl,t.norm]

theorem Spot.full [LocalFormation] : a.ledger.Full where
  coherent := a.coherent
  all _ := trivial
  cyclic := by
    intro F E f i g d x r gen hx
    obtain ⟨b,⟨s⟩⟩ := a.extend i.toClosureHom
    obtain ⟨c,⟨t⟩⟩ := b.extend g.toClosureHom
    obtain ⟨y,rfl⟩ := (s.mem x).mp ((d.mem_sub _).mp ⟨_,hx⟩)
    have e : g.q (b.gal y) = r := d.inj (by rw [d.sub_q,hx,← s.gal]; rfl)
    obtain ⟨z,hz,ez⟩ := t.power y (by rw [e]; exact gen)
    rw [a.mark i s rfl,← map_pow, ← hz,← Square.incl_comp,
      a.mark _ (t.comp s) (congrArg Arrow.toClosureHom d.eq)]
    exact ez

end OAI.NumberTheory.Langlands.GlobalAssembly
