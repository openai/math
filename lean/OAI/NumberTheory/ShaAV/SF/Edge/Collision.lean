module

public import OAI.NumberTheory.ShaAV.SF.Edge.Interface
import OAI.NumberTheory.ShaAV.SF.Edge.Price
import OAI.NumberTheory.ShaAV.SF.Edge.Packing
import OAI.NumberTheory.ShaFiniteness.Thermal.Packing

/- Modified from ShaFiniteness.Edge.Collision; see also credits in ShaFiniteness. -/


namespace OAI.NumberTheory.ShaFiniteness
namespace EdgeV
open OAI.NumberTheory.HeckeWeil.AR Ops

private structure Copy {u : ParamV} (p p' : PacketV u) (g : Gate) : Prop where
  m (x) : p'.m (g x) = p.m x
  b (x) : p'.b (g x) = p.b x

private lemma copy {u : ParamV} (p p' : PacketV u) : ∃ g, Copy p p' g := by
  obtain ⟨g, h⟩ := p'.full.balanced.exists_gate p.full.balanced
  exact ⟨g, fun x => congrArg Prod.fst (h x), fun x => congrArg Prod.snd (h x)⟩

section
variable {u : ParamV} {p p' : PacketV u} {g : Gate} (h : Copy p p' g)
  {X : Type*} [Flags X] (m : Meter X) (q : Key u)
include h

private lemma copy_point (e) : m.act g (point m p q e) = point m p' q e :=
  m.act_f u.base g (p.balanced_tag q e) (p'.balanced_tag q e)
    (by simp [PacketV.tag, h.m, h.b])

private lemma copy_cell : ∀ c, m.act g (cell m p q c) = cell m p' q c
  | none => m.act_f u.base g (balanced p q 0) (balanced p' q 0)
      (by simp [joint, PacketV.tag, h.m, h.b])
  | some _ => copy_point h m q _

end

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : ParamV} (p : PacketV u) (q : V → Key u)

private lemma invariant (p' : PacketV u) (e : Dir u) : T.digitV q p e = T.digitV q p' e := by
  obtain ⟨g,h⟩ := copy p p'
  have act : s.meter.act g (E T p q e) = E T p' q e := by
    simp only [E, ← T.law.act, copy_point h]
  rw [digit, digit, ← act, ← s.meter.act_f u.base g p.m.balanced p'.m.balanced (by simp [h.m]),
    ← s.meter.act_f u.base g p.full.balanced p'.full.balanced
      (by simp [PacketV.full_apply, h.m, h.b]),
    pair_gateAct, pair_gateAct]

private lemma collide :
    ∃ e : Dir u, IsEdgeV e ∧ |T.digitV q p e| ≤ 1 / u.P ^ 4 := by
  obtain ⟨fam, disj, -⟩ := PacketV.exists_family u ℕ Set.infinite_univ
  choose g hg using fun j => copy p (fam j)
  let c (v : V) (i : Vertex u) := code (q v) (dir i)
  let x (v : V) := cell s.meter p (q v)
  have ray (i) : Edge.starV T c x (some i) = E T p q (dir i) :=
    congrArg T.phi (funext fun _ => cell_code ..)
  let D : Edge.StarsV T u.big u.Γ (Vertex u) := {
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
  haveI := Thermal.packing.{1}
  have hg : u.g ≤ u.P := by money
  obtain ⟨i,j,hij,h⟩ := D.collision hg log_card
  exact ⟨_, edge hij, digit_small T p q i j (by rw [← ray, ← ray]; exact h)⟩

end EdgeV

/-- Edge collision in tensor models. -/
public instance edgeCollisionV : EdgeCollisionV where
  digit_eq T _ q p := EdgeV.invariant T p q
  collision T _ q p := EdgeV.collide T p q

end OAI.NumberTheory.ShaFiniteness
