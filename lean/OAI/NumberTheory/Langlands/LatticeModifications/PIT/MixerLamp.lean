module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cablecut
public import OAI.NumberTheory.Langlands.Length.LengthBipro
public import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Powered mixer and its cost
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I : Type} [Fintype I] {B : Bench} {p : Lamp B}

theorem Film.ν_bp (q : Film) (X : I → q.C) :
    q.ν (bipro X) = ∑ i, q.ν (X i) := by
  have e : q.depth (bipro X) = bipro.map fun i => q.depth (X i) :=
    bipro.ext_out fun i => by rw [q.natural, bipro.incl_map]
  simp only [q.cost, e, Length.apply_bipro, Length.rk_bipro_map,
    ← Finset.mul_sum, Finset.sum_sub_distrib]

theorem Film.ν_cable (q : Film) {X : I → q.C} {x} (a : Cable X x) :
    q.ν x = ∑ i, q.ν (X i) := by
  rw [← q.iso a.frame, ν_bp]

theorem Cable.cut_via {D : Ac.{0}} [Abel D] {X Y : I → D} {x} (a : Cable X x)
    (e : ∀ i, IsoA (Y i) (X i)) (U : ∀ i, Sb (Y i)) :
    (a.via e).cut U = a.cut (fun i => (e i).hom.push (U i)) := by
  rw [Cable.cut_eq]
  dsimp only [Cable.via]
  constructor
  · intro i; rw [Mor.seq_push]; apply a.incl_push
  · intro i; rw [Mor.seq_push, a.proj_push, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

namespace Lamp

variable (w : p.eye.Power)

theorem ν_bp (p : Lamp B) (X : I → p.C) :
    p.ν (bipro X) = ∑ i, p.ν (X i) :=
  p.film.ν_bp _

theorem ν_cable {X : I → p.C} {x} (a : Cable X x) : p.ν x = ∑ i, p.ν (X i) :=
  p.film.ν_cable a

theorem Bright.cyl_eq (h : p.Bright) {X} (U : p.Cut X) (E) :
    w.cyl E U = p.wr U E := by
  obtain ⟨a,rfl⟩ := h.rich.range U
  rw [h.wr_range, ← Mor.push_top, w.cyl_push, w.cyl_top, Mor.push_top]

namespace Full

variable (h : p.Full)
include h

theorem cylinder_scalar {a} (ha : p.Compatible a) (x : p.C) (E) :
    (w.T.right E).map (a.app x) = a.app ((w.T.right E) x) := by
  have nat {x y : p.C} (f : Mor x y) : f ≫ₐ a.app y = a.app x ≫ₐ f := a.natural f
  have eq (X : B.N) : (w.T.right E).map (a.app (p.eval X)) =
      a.app ((w.T.right E) (p.eval X)) := by
    apply (w.move X E).hom_monic.cancel.mp
    rw [w.wr_eq, ← nat, ha]
  obtain ⟨X,π,b⟩ := h.roof x
  apply ((w.scales E).exact.map_epic b).cancel.mp
  rw [← AF.map_seq, nat, AF.map_seq, eq, nat]

theorem cylinder_ν (x : p.C) (E) :
    p.ν ((w.T.right E) x) = p.ν x * B.rank E := by
  have c (y : p.C) : p.ν y = p.factor * (len p.C y - (len p.C).rk (p.τ.app y)) :=
    p.film.cost _
  rw [c, c, ← cylinder_scalar w h h.wr, (w.scales E).len_mul, (w.scales E).rk_mul,
    ← mul_sub, mul_comm (B.rank E), mul_assoc]

end Full

variable (E : I → B.N)

omit [Fintype I] in
@[instance_reducible]
def mixer : Mixer (fun _ : I => p.C) p.C where
  lane i := w.T.right (E i)
  exact i := (w.scales (E i)).exact

theorem Full.mix_ν (h : p.Full) (X : I → p.C) :
    p.ν ((mixer w E).fuse.obj X) = ∑ i, p.ν (X i) * B.rank (E i) := by
  change p.ν (bipro fun i => (w.T.right (E i)) (X i)) = _
  simp only [ν_bp, h.cylinder_ν]

variable {V W : I → B.N} {x y : p.C}
variable (a : Cable (fun i => p.eval (V i ⊗ₒ E i)) x)
variable (b : Cable (fun i => p.eval (W i ⊗ₒ E i)) y)

def coil : (mixer w E).fuse.Seam (fun i => p.eval (V i)) x :=
  (mixer w E).weave (a.via fun i => w.move (V i) (E i))

theorem coil_arrow (f : ∀ i, Mor (p.eval (V i)) (p.eval (W i))) (g : Mor x y) :
    (coil w E a).Arrow (coil w E b) f g ↔
      ∀ i, a.incl i ≫ₐ g = p.eye.active.wr (f i) (E i) ≫ₐ b.incl i := by
  rw [coil, coil, Mixer.weave_arrow]
  refine forall_congr' fun i => ?_
  dsimp only [Cable.via, mixer]
  rw [Mor.seq_assoc, ← Mor.seq_assoc ((w.T.right _).map _), w.wr_eq, Mor.seq_assoc]
  exact (w.move _ _).hom_epic.cancel

theorem Bright.coil_cut (g : p.Bright) (U : ∀ i, p.Cut (V i)) :
    (coil w E a).cut U = a.cut (fun i => p.wr (U i) (E i)) := by
  rw [coil, Mixer.weave_cut, Cable.cut_via]
  exact congrArg a.cut (funext fun i => g.cyl_eq w (U i) (E i))

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
