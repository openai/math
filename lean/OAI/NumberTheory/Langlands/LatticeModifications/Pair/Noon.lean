module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectSwap

/-!
# Changing a kernel's eye naturally

A Deal on album readings has a bare kernel on every pair of eyes.
If you use a *natural iso* between readings on one side to
change wires, the active image of the kernel is carried across.
So in particular peers (MS 'representative' changes) act on
kernel readings, even after the padding of `Reading`.

Similarly any Hall edge (as used on the pencil) preserves the kernel,
already on passive wires (`edge_left`, `edge_right`). See the MS
two readings of a pairing, `pair:datum`.

No asynchrony hypothesis: this follows directly from the
partial lift, using the transformation on its target.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open ActionA

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

namespace Deal
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M] {b : Bank S}
  {a : Deal x y M}

private lemma square
    (p : a.Good b)
    {i j : x.ix} (k : y.ix) (Ω : M) (n : AT (x.view i) (x.view j))
    (c : Mor (x.real (x.wire i ⊗ₒ y.wire k)) (x.real (x.wire j ⊗ₒ y.wire k)))
    (t : ((x.atom i).run (y.wire k)).hom ≫ₐ n.app (x.w (y.wire k)) =
        c ≫ₐ ((x.atom j).run (y.wire k)).hom) :
    ∃ (z : x.cat.ac) (f : Mor _ (x.view i z)) (g : Mor _ (x.view j z)),
      f.ker = x.real.sub (a.ker i k Ω) ∧
      g.ker = x.real.sub (a.ker j k Ω) ∧
      f ≫ₐ n.app z = c ≫ₐ g := by
  obtain ⟨u,h⟩ := p.toValid.lifts k Ω
  have : LengthComplete x.coeff := p.left_complete
  have ex := p.left.scale.exact
  have ker (i) :
      ((x.atom i).output (u.arrow Ω)).ker = x.real.sub (a.ker i k Ω) :=
    (h.assembly i).ker_eq
      ⟨by rw [p.toValid.bot, AF.sub_top],
       fun _ _ => by rw [p.toValid.sup, ex.sub_inf]⟩ le_rfl
  refine ⟨_, _, _, ker i, ker j, ?_⟩
  unfold Atom.output
  erw [Mor.seq_assoc, n.natural, ← Mor.seq_assoc, t, Mor.seq_assoc]

/-- Pencil arrows on the left. -/
lemma Good.edge_left (p : a.Good b)
    {i j : x.ix} {f : Mor (x.wire i) (x.wire j)} {n : AT (x.view i) (x.view j)}
    (h : (x.bus i).Edge (x.bus j) f n) (k : y.ix) (Ω : M) :
    (f ▷ₐ y.wire k).push (a.ker i k Ω) ≤ a.ker j k Ω := by
  obtain ⟨z,g,g',s,s',t⟩ := square p k Ω n (x.real.map (f ▷ₐ y.wire k)) (h _)
  apply p.left.scale.faithful_one.sub_le_sub.mp
  rw [p.left.scale.exact.sub_push, ← s, ← s', Mor.push_le_iff, ← Mor.ker_seq, ← t]
  exact g.ker_le_seq _

/-- Pencil arrows on the right. -/
lemma Good.edge_right (p : a.Good b)
    {i j : y.ix} {f : Mor (y.wire i) (y.wire j)} {n : AT (y.view i) (y.view j)}
    (h : (y.bus i).Edge (y.bus j) f n) (k : x.ix) (Ω : M) :
    (x.wire k ◁ₐ f).push (a.ker k i Ω) ≤ a.ker k j Ω := by
  have e := (tBraid ..).hom.push_mono (p.swap.edge_left h k Ω)
  simp only [Deal.swap] at e
  erw [braid_push_push,
    (tBraid ..).hom_epic.push_pull, (tBraid ..).hom_epic.push_pull] at e
  exact e

end Deal

namespace Album

variable {S E : Ac.{0}} {F : AF S E} {C : TriCat.{0}} {I : Type*}
    (v : Album F C I)

def changeEyes {i j} (n : AI (v.view i) (v.view j)) :
    IsoA (F (v.wire i)) (F (v.wire j)) :=
  (v.read i).trans <| (n.app v.seed).trans <| (v.read j).symm

variable {v}
  [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {y : ActionA E S} {z : (regular S).ModData y F}
  {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
  (s : v.SetUp z d r)

lemma SetUp.run_change {i j} (n : AI (v.view i) (v.view j)) (B : S) :
    (s.stage.run i B).hom ≫ₐ (n.app (s.stage.w B)).hom =
      A.wr (v.changeEyes n).hom B ≫ₐ (s.stage.run j B).hom := by
  refine s.stage.wire_formula s.stage (n.hom.pre s.stage.cast) _ ?_ s.shared.bank s.shared.gen _
  apply ((v.view j).iso s.chair).hom_isIso.cancel_right.mp
  erw [Mor.seq_assoc, AF.iso_hom, ← n.natural,
    ← Mor.seq_assoc, s.chair_eq, Mor.seq_assoc (v.changeEyes n).hom, s.chair_eq]
  simp [changeEyes]
  rfl

omit [Measured E] in
private lemma puzzle {X Y W Z : E} (u : IsoA X Y) (f : Mor X W) (g : Mor Y Z)
    (v : IsoA W Z) (h : f ≫ₐ v.hom = u.hom ≫ₐ g) :
    u.hom.push f.ker = g.ker := by
  rw [← v.hom_monic.ker_seq f, h, Mor.ker_seq, u.hom_epic.push_pull]

variable {x : Hall S} {M : Type} [GeneralizedBooleanAlgebra M] {b : Bank S}

lemma SetUp.read_left {a : Deal s.hall x M} (p : a.Good b)
    {i j} (n : AI (v.view i) (v.view j)) (k : x.ix) (Ω : M) :
    ReadsLeft A (v.changeEyes n) (a.ker i k Ω) (a.ker j k Ω) := by
  obtain ⟨z,f,g,h,h',w⟩ := Deal.square p k Ω n.hom (A.wr (v.changeEyes n).hom (x.wire k))
    (s.run_change n _)
  unfold ReadsLeft
  erw [← h, ← h']
  exact puzzle (A.wrIso (v.changeEyes n) (x.wire k)) f g (n.app z) w

lemma SetUp.read_right {a : Deal x s.hall M} (p : a.Good b)
    {i j} (n : AI (v.view i) (v.view j)) (k : x.ix) (Ω : M) :
    ReadsRight A (v.changeEyes n) (a.ker k i Ω) (a.ker k j Ω) := by
  have t := (s.read_left p.swap n k Ω).swap s.shared.scale.exact
  simp only [Deal.swap] at t
  erw [(tBraid ..).hom_epic.push_pull, (tBraid ..).hom_epic.push_pull] at t
  exact t

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
