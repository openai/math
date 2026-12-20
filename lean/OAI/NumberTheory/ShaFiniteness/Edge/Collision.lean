module

public import OAI.NumberTheory.ShaFiniteness.Edge.Interface
import OAI.NumberTheory.ShaFiniteness.Edge.Price
import OAI.NumberTheory.ShaFiniteness.Edge.Packing
import OAI.NumberTheory.ShaFiniteness.Thermal.Packing

namespace OAI.NumberTheory.ShaFiniteness
namespace Edge
open OAI.NumberTheory.HeckeWeil.AR Ops

private structure Copy {u : Param} (p p' : Packet u) (g : Gate) : Prop where
  m (x) : p'.m (g x) = p.m x
  b (x) : p'.b (g x) = p.b x

private lemma copy {u : Param} (p p' : Packet u) : ∃ g, Copy p p' g := by
  obtain ⟨g, h⟩ := p'.full.balanced.exists_gate p.full.balanced
  exact ⟨g, fun x => congrArg Prod.fst (h x), fun x => congrArg Prod.snd (h x)⟩

section
variable {u : Param} {p p' : Packet u} {g : Gate} (h : Copy p p' g)
  {X : Type*} [Flags X] (m : Meter X) (q : Key u)
include h

private lemma copy_point (e) : m.act g (point m p q e) = point m p' q e :=
  m.act_f u g (p.balanced_tag q e) (p'.balanced_tag q e)
    (by simp [Packet.tag, h.m, h.b])

private lemma copy_cell : ∀ c, m.act g (cell m p q c) = cell m p' q c
  | none => m.act_f u g (balanced p q 0) (balanced p' q 0)
      (by simp [joint, Packet.tag, h.m, h.b])
  | some _ => copy_point h m q _

end

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : Param} (p : Packet u) (q : V → Key u)

private lemma invariant (p' : Packet u) (e : Dir u) : T.digit q p e = T.digit q p' e := by
  obtain ⟨g,h⟩ := copy p p'
  have act : s.meter.act g (E T p q e) = E T p' q e := by
    simp only [E, ← T.law.act, copy_point h]
  rw [digit, digit, ← act, ← s.meter.act_f u g p.m.balanced p'.m.balanced (by simp [h.m]),
    ← s.meter.act_f u g p.full.balanced p'.full.balanced (by simp [Packet.full_apply, h.m, h.b]),
    pair_gateAct, pair_gateAct]

private lemma collide :
    ∃ e : Dir u, IsEdge e ∧ |T.digit q p e| ≤ 1 / u.P ^ 4 := by
  obtain ⟨fam, disj, -⟩ := Packet.exists_family u ℕ Set.infinite_univ
  choose g hg using fun j => copy p (fam j)
  let c (v : V) (i : Vertex u) := code (q v) (dir i)
  let x (v : V) := cell s.meter p (q v)
  have ray (i) : star T c x (some i) = E T p q (dir i) :=
    congrArg T.phi (funext fun _ => cell_code ..)
  let D : Stars T u (Vertex u) := {
    code := c
    x := x
    center _ _ := cell_center ..
    gaussian v := cell_law s.meter p (q v) s.normalized
    diff v := cell_diff s.meter p (q v) s.normalized
    radius i := by rw [ray]; exact radius T p q i
    bits j := (fam j).bits
    disj := fun _ _ hij => Finset.disjoint_coe.mpr (disj hij)
    copy := g
    ch j v k := (copy_cell (hg j) s.meter (q v) k).symm ▸ cell_ch _ (fam j) _ _
  }
  have := Thermal.packing.{1}
  obtain ⟨i,j,hij,h⟩ := D.collision log_card
  exact ⟨_, edge hij, digit_small T p q i j (by rw [← ray, ← ray]; exact h)⟩

end Edge

/-- Edge collision in tensor models. -/
public theorem edgeCollision : EdgeCollision where
  digit_eq T _ q p := Edge.invariant T p q
  collision T _ q p := Edge.collide T p q

end OAI.NumberTheory.ShaFiniteness
