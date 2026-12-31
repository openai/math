module

public import OAI.NumberTheory.Langlands.MarkerSide
public import OAI.NumberTheory.Langlands.Mark.Rename
public import OAI.NumberTheory.Langlands.BlochKato.Landing
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Pass
import OAI.NumberTheory.Langlands.SGBasic

/-!
# Landings on product registers; equivariance
-/

public section

namespace OAI.NumberTheory.Langlands

open Mark ArithmeticIntersections Packet BlochKato
open scoped Pointwise

variable {R : Arith} {W : Wires R} {r : Regs finiteKit.groupoid R}
  {A B C D : Lab finiteKit} {p : Place A} {q : Place B}
  {X Y : Ctx Tag} {U V : Word}

namespace ArithmeticIntersections.Regs

variable (r)

@[simp] theorem bGate_refl (A : Lab finiteKit) : r.bGate (.refl A) = .refl _ :=
  r.bus.map_id A

theorem bGate_trans (f : A.Gate B) (g : B.Gate C) :
    r.bGate (f.trans g) = (r.bGate f).trans (r.bGate g) :=
  r.bus.map_seq f g

theorem bGate_symm (f : A.Gate B) : r.bGate f.symm = (r.bGate f).symm :=
  r.bus.map_inv f

theorem bGate_prod (f : A.Gate B) (g : C.Gate D) :
    (r.bMul A C).trans (r.bGate (f.prod g)) =
      ((r.bGate f).tensor (r.bGate g)).trans (r.bMul B D) :=
  (r.bus.mul_nat f g).symm

end ArithmeticIntersections.Regs

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.MarkerLanding

open Mark ArithmeticIntersections Packet Port
open scoped Pointwise

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
  (m : MarkerLanding r M)
  {A B : Lab finiteKit} {a : Mat}

private theorem trans_land {p : Place A} {q : Place B} {k : BPort (r.bundle A) (r.bundle B)}
    {X Y : Word} (j : X.Ar Y) (e : Y.Placement) (hp hq)
    (eq : k.trans (m.raw q e hq) = (m.raw p (e.pull j) hp).trans (W.port j)) :
    (k.map M.m.bundleT).trans (m.land q) = m.land p := by
  rw [← m.land_raw q e hq, ← trans_assoc, ← map_trans, eq, map_trans, trans_assoc,
    ← m.valid.land_pull, m.land_raw]

section
variable (p : Place A) (q : Place B) (d : Disjoint p.wires q.wires)

private theorem land_both :
    ((r.bLeft A B).map M.m.bundleT).trans (m.land (p.times q d)) = m.land p ∧
    ((r.bRight A B).map M.m.bundleT).trans (m.land (p.times q d)) = m.land q := by
  obtain ⟨X,e,he,h⟩ := p.cover_disjoint (.of_finite q.finite) d
  obtain ⟨Y,f,hf,h'⟩ := q.cover_disjoint e.local_range h.symm
  have df := h'.symm
  have hw : (p.times q d).wires ⊆ (e.pair f df).range := by
    rw [Place.wires_times, e.range_pair]; exact Set.union_subset_union he hf
  have hl : W.port (Word.inl X Y) = Port.inl _ _ := Ctx.Emb.port_inl W.label _ _
  have hr : W.port (Word.inr X Y) = Port.inr _ _ := Ctx.Emb.port_inr W.label _ _
  constructor
  · apply m.trans_land (Word.inl X Y) (e.pair f df) he hw
    rw [Regs.bLeft, trans_assoc, m.raw_times p q d e f df he hf, hl]
    exact inl_trans_tensor _ _
  · apply m.trans_land (Word.inr X Y) (e.pair f df) hf hw
    rw [Regs.bRight, trans_assoc, m.raw_times p q d e f df he hf, hr]
    exact inr_trans_tensor _ _

theorem land_left :
    ((r.bLeft A B).map M.m.bundleT).trans (m.land (p.times q d)) = m.land p :=
  (m.land_both p q d).1

theorem land_right :
    ((r.bRight A B).map M.m.bundleT).trans (m.land (p.times q d)) = m.land q :=
  (m.land_both p q d).2

theorem put_left (x : (r.bundle A).arrayPP.pred a) :
    m.put (p.times q d) ((r.bLeft A B).arrayPP x) = m.put p x :=
  m.put_trans (m.land_left p q d) x

theorem put_right (x : (r.bundle B).arrayPP.pred a) :
    m.put (p.times q d) ((r.bRight A B).arrayPP x) = m.put q x :=
  m.put_trans (m.land_right p q d) x

theorem putCut_left (x : (r.bundle A).Cut) :
    m.putCut (p.times q d) ((r.bLeft A B).cut x) = m.putCut p x :=
  m.putCut_trans (m.land_left p q d) x

theorem putCut_right (x : (r.bundle B).Cut) :
    m.putCut (p.times q d) ((r.bRight A B).cut x) = m.putCut q x :=
  m.putCut_trans (m.land_right p q d) x

end


section
variable {g : Sym} (p : Place A)

theorem raw_smul {X : Word} (e : X.Placement) (h h') :
    m.raw (g • p) (g • e) h' = m.raw p e h :=
  m.raw_sym g p _ rfl (fun x => by rw [Place.smul_apply, inv_smul_smul]) e _ _

theorem land_smul {u} (h : M.Lifts g u) :
    (m.land p).trans (.ofIso u) = m.land (g • p) := by
  obtain ⟨X,e,he⟩ := Word.Placement.exists_cover _ p.finite
  have he' : (g • p).wires ⊆ (g • e).range := by
    rw [Place.wires_smul, Word.Placement.range_smul]
    exact Set.image_mono he
  rw [← m.land_raw p e he, trans_assoc, h.ports, ← m.land_raw (g • p) _ he', m.raw_smul p e he]

theorem smul_put (g : Sym) (x : (r.bundle A).arrayPP.pred a) :
    g • m.put p x = m.put (g • p) x := by
  apply m.valid.rep_injective
  obtain ⟨u,h⟩ := m.valid.lifts g
  rw [← h.app, m.rep_put, m.rep_put, ← Port.arrayPP_trans, m.land_smul p h]

theorem smul_putCut (g : Sym) (x : (r.bundle A).Cut) :
    g • m.putCut p x = m.putCut (g • p) x :=
  m.smul_put p g _

theorem supports_put (x : (r.bundle A).arrayPP.pred a) :
    Supports p.wires (m.put p x) :=
  fun g h => by rw [m.smul_put, p.supports g h]

theorem supports_putCut (x : (r.bundle A).Cut) :
    Supports p.wires (m.putCut p x) :=
  m.supports_put p _

end

end OAI.NumberTheory.Langlands.BlochKato.MarkerLanding
