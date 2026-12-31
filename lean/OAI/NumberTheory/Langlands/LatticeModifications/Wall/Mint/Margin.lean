module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.OrderAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.KRoof
import OAI.NumberTheory.Langlands.AG.GD.Refuge.RefugeRestrict
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform

/-! # Order a certificate relative to a smaller support -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Space _root_.CategoryTheory Counter

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A]
  {T : Node.Tower R.k A}
  {M : Node R.k}

namespace Window

variable {X : Node R.k} {P : Counter S σ}

/-- Present a window at M using a map to M; the support read can be
smaller than the support on the original window. -/
def backedBy (w : Window X P) (u : X.Map M) : Window M P :=
  ⟨_, w.map.trans u.map⟩

lemma backedBy_sub (w : Window X P) (u : X.Map M) : (w.backedBy u).view.cap ⊆ w.view.cap := by
  intro x h
  apply u.sub
  change ptMap u.f (ptMap w.f x) ∈ M.cap
  rw [← ptMap_comp]
  exact h

end Window

namespace City

universe b

variable {C : City.{b} S σ T} [C.Wealthy]

namespace Slice
variable {i : C.Site} (v : i.X.Map M)

def tower (N : Node R.k) : Node.Tower R.k Unit :=
  ⟨fun _ => N, fun _ => .refl _, fun _ => Node.Map.strict_refl⟩

def city : City S σ (tower M) where
  cells _ := { j // Nonempty (C.Road i j)}
  q x := x.val.Q
  win x := x.val.w.backedBy (x.property.some.step.trans v)
  moves x y := C.battalion.moves x.val y.val

def extendCell {u} (x : (city v).cells u) {k} {f}
    (h : f ∈ C.battalion.moves x.val k) : (city v).cells () :=
  ⟨k, ⟨Battalion.Move.comp ⟨_, h⟩ x.property.some⟩⟩

lemma rich : (city v).battalion.Rich where
  sees x := C.battalion.sees x.2.1
  nice h := C.battalion.regular.nice h
  id x := C.battalion.regular.id x.2.1
  comp g f := C.battalion.regular.comp g f
  healthy x := C.battalion.healthy x.2.1
  floor x := C.battalion.floor x.2.1
  tiny x J h := by
    obtain ⟨k, f, p, w⟩ := Battalion.Rich.tiny x.2.1 J h
    exact ⟨⟨(), extendCell v x.2 p⟩, f, p, w⟩
  meets x _ _ hd he := by
    obtain ⟨k, f, p, w⟩ := Battalion.Rich.meets x.2.1 hd he
    exact ⟨⟨(), extendCell v x.2 p⟩, f, p, w⟩

lemma flourishes : (city v).Flourishes where
  rich := rich v
  ore := by
    intro x y _ _ _ a b
    obtain ⟨_, s, c, t⟩ := Flourishes.ore (C := C) a b
    exact ⟨⟨(), extendCell v y.2 c⟩, s, c, t⟩
  square := by
    intro _ _ x y f
    let p := x.property.some
    let g : C.Road x.val y.val := ⟨f.ref, f.mem⟩
    refine ⟨by trivial, ⟨?_⟩⟩
    exact ((p.along.some.symm.pre g.ref.map).trans
      (Road.along (Battalion.Move.comp g p)).some).post v.map
  advance _ x _ := by
    have := rich v
    exact ⟨_, by trivial, x, ⟨Battalion.Move.id _⟩⟩

lemma haven : (city v).Haven := by
  intro _ x L h
  obtain ⟨b, k, f, u, r, hp⟩ := Wealthy.haven x.1.2 L h
  let y := extendCell v x f.mem
  refine ⟨(), y, ⟨f.ref, f.mem⟩, u, ?_⟩
  -- restrict polar factorization along smaller cap
  let w := (city v).win y
  let z := C.win k
  have s : w.view.cap ⊆ z.view.cap := z.backedBy_sub _
  have m : Set.MapsTo (ptMap (𝟙 _)) w.view.cap z.view.cap := by
    intro p h
    rw [ptMap_id]
    exact s h
  let a := z.view.closedCap.lift w.view.closedCap.ι
    fun p => map_mem_red _ m p.property
  let t := w.view.capIncl.lift (f := z.view.closedCap.ι) a rfl
  exact ⟨_, hp.pre t⟩

lemma wealthy : (city v).Wealthy :=
  have := flourishes v
  ⟨haven v, fun _ x => Wealthy.lights x.1.2⟩

end Slice

/-- Order a script at a specified Gate for a marginal viewpoint
(e.g. a smaller support). -/
theorem margin [Finite σ] [OrderAPI.{b} R]
    {i : C.Site} (v : i.X.Map M)
    (gate : ∃ L : ELine i.Q.M.special.gd,
      EPicR.cls L ∈ i.Q.M.special.gd.positive ∧ EPicR.cls L ∈ i.Q.L.range)
    (x : M.K) (n : ℕ) :
    ∃ j : C.Site, ∃ f : C.Road i j, ∃ s,
      Priced j.Q s n ∧ (j.w.backedBy (f.step.trans v)).Matches s n x := by
  have := Slice.wealthy v
  have g : (Slice.city v).Gates :=
    fun _ => ⟨⟨i, ⟨Battalion.Move.id _⟩⟩, gate⟩
  obtain ⟨_, _, j, s, p, e⟩ := (Slice.city v).honors g (a := ()) x n
  refine ⟨j.1, j.property.some, s, p, ?_⟩
  rw [← Node.Map.kPull_refl x]
  exact e

end City

namespace Window

variable [Finite σ] {X : Node R.k} {P : Counter S σ}
    {w : Window X P} {u : X.Map M}

lemma Matches.of_backedBy {s n x} (h : (w.backedBy u).Matches s n x) :
    w.Matches s n (u.kPull x) := by
  intro _ _ a _ b r m
  have t := h a ⟨b.f, b.map, fun _ p => b.sub (w.backedBy_sub u p)⟩ r m
  rw [← Node.Map.kPull_trans] at t
  rw [← Node.Map.kPull_trans, ← Node.Map.kPull_trans]
  exact t

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [WK.StackAPI R.k] [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k]

lemma Voucher.of_backedBy {s n α} (h : (w.backedBy u).Voucher s n α) :
    w.Voucher s n (u.pull α) := by
  obtain ⟨p, x, t, e⟩ := h
  refine ⟨p, u.kPull x, t.of_backedBy, ?_⟩
  rw [← u.pull_charge, ← u.pull_part, e, u.pull_part]

end Window
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
