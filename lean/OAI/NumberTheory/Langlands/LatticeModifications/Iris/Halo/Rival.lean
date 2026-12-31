module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Sensor
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-! # Charging a ticket to a competitor -/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo

open CategoryTheory.Langlands
open Palet Gadget
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X Y Z : N}

private theorem punches {D H} (v : Mor D (Y ⊗ₒ H)) (U : G.c.Cut X) :
    G.c.map (X ◁ₐ v ≫ₐ (tAssoc ..).inv) (G.c.wr U D) ≤
      G.c.wr (G.rect U ⊤) H := by
  rw [Palet.map_seq,G.wr_eq U,map_rect,map_aid]
  apply le_trans _ (G.assoc_wr U ⊤ H).inv.eq.le
  rw [wr_top]
  exact G.c.map_mono _ (G.rect_mono le_rfl le_top)

private theorem rival {D H E} (v : Mor D (Y ⊗ₒ H)) (A : G.c.Cut X)
    (f : Mor (X ⊗ₒ Y) Z) (B : G.c.Cut Z)
    (hD : G.c.rank D = 1) (hE : G.c.rank E = 1) (U : G.c.Cut (X ⊗ₒ E)) :
    gap (G.c.wr A D) (blocked G B f v) ≤ gap (G.c.wr A E) U +
      gap (batch G f U ⊤) (G.c.wr B E) * G.c.rank H := by
  let m := plug v (castAlong f E)
  have e : G.c.cost (G.c.wr (G.c.wr A D) E) (plug v f ▷ₐ E)
      (G.c.wr (G.c.wr B H) E) =
      G.c.cost (G.c.wr (G.c.wr A E) D) m (G.c.wr (G.c.wr B E) H) := by
    apply ((G.c.assoc_wr_wr ..).seq ((G.c.wl_wr _ (tBraid ..).hom_isIso).seq
      (G.c.assoc_wr_wr ..).inv)).cost
        ((G.c.assoc_wr_wr ..).seq ((G.c.wl_wr _ (tBraid ..).hom_isIso).seq
          (G.c.assoc_wr_wr ..).inv))
    unfold m castAlong plug
    strings
  rw [cost_wr,hE,mul_one,cost_comap,cost_comap] at e
  change gap _ (blocked G B f v) = gap _ (G.c.comap m _) at e
  rw [e]
  apply (gap_triangle _ (G.c.wr U D) _).trans
  rw [gap_wr,hD,mul_one, ←gap_wr, ←G.gap_gc]
  refine add_le_add le_rfl (gap_mono_left ?_ _)
  unfold m plug
  rw [←Mor.seq_assoc,Palet.map_seq,batch,←map_wr]
  exact G.c.map_mono _ (punches G ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Sensor
open Filter
open scoped Ac
variable {I : Type} {d : Desk I}
variable {X Y : Cord d} [Rich X] [Rich Y] {s : ℝ} (q : Sensor Y s)

def hit (a : Patch X) (b : Patch (X*Y)) :=
  toll (wall q.D a) ((q.lens X).pre (wall q.E b))

private def self (X : Cord d) : X.Arr X := fun _ => aid _

private theorem score (A : X.Cut) (B : (X*Y).Cut) :
    q.hit (post X A) (post _ B) =
      (X*q.D).loss (X.frame q.D A)
        (trap X Y _ q.D q.E q.val (self (X*Y)) B) := by
  have e : relay X Y _ q.D q.E q.val (self (X*Y)) = q.pulse.plug X := by
    funext i
    change X.wire i ◁ₐ q.pulse.val i ≫ₐ (tAssoc ..).inv ≫ₐ
      aid (X.wire i ⊗ₒ Y.wire i) ▷ₐ q.pulse.E.wire i =
      X.wire i ◁ₐ q.pulse.val i ≫ₐ (tAssoc ..).inv
    strings
  rw [trap,e]
  rfl

private theorem compete (A : X.Cut) (B : (X*Y).Cut)
    {E} (hE : Tariff.Battery E) (U) :
    q.hit (post X A) (post _ B) ≤ (X*E).loss (X.frame E A) U +
      s⁻¹ • (X*Y*E).loss (castBox X Y _ E (self (X*Y)) U ⊤) ((X*Y).frame E B) := by
  rw [score]
  unfold Cord.loss Desk.price
  rw [←Bud.lot_smul, ←Bud.lot_add]
  apply Bud.lot_mono
  filter_upwards [(clear X).pos, up X,hE.one,hE.rank,
    q.power.battery.one,q.power.battery.rank,q.power.rank,q.power.unit]
    with i sc xi eo er qo qr qh qu
  change _ / (_ * (X.unit i * q.pulse.D.unit i)) ≤
    _ / (_ * (X.unit i * E.unit i)) +
      _ * (_ / (_ * (X.unit i * Y.unit i * E.unit i)))
  rw [eo,qo,mul_one,mul_one]
  apply (div_le_div_of_nonneg_right
    (rival (d.g i) (q.val i) (A i) (aid _) (B i) qr er (U i)) (mul_pos sc xi).le).trans
  rw [add_div]
  apply add_le_add le_rfl

  change (d.g i).c.rank _ = _ at qh
  rw [qh,qu]
  exact (show ∀ z : ℝ, z * (1 / (s * Y.unit i)) / (d.scale i * X.unit i) ≤
    s⁻¹ * (z / (d.scale i * (X.unit i * Y.unit i))) from
    fun _ => le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)) _

theorem stretch {t} (p : Sensor Y t) (hst : s ≤ t) (hp : Single p.pulse ⊤ t)
    (a : Patch X) (b : Patch (X*Y)) :
    s • q.hit a b ≤ t • p.hit a b := by
  obtain ⟨A,rfl⟩ := present _ a
  obtain ⟨B,rfl⟩ := present _ b
  obtain ⟨E,hE,U,-,hU⟩ := hp.ticket _ _ (up X) (compatible X Y) (self _) A B
  have := rich_bat (clear X) hE
  rw [score p]
  refine (smul_le_smul_of_nonneg_left (q.compete A B hE U) q.pos.le).trans
    (le_trans ?_ (smul_le_smul_of_nonneg_left hU p.pos.le))
  rw [smul_add,smul_add,smul_inv_smul₀ q.pos.ne', smul_inv_smul₀ p.pos.ne']
  exact add_le_add (smul_le_smul_of_nonneg_right hst (nonneg _ ..)) le_rfl


end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Sensor

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
variable {I : Type} {d : Desk I} {J : Type*}
variable (X : Cord d) [Rich X]

theorem post_many (s : Finset J) (f : J → X.Cut) :
    post X (s.inf f) = s.inf (fun j => post X (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.inf_insert,Finset.inf_insert,post_inf,ih]

variable {X} (Y : Cord d) [Rich Y]

theorem wall_many (s : Finset J) (f : J → Patch X) :
    wall Y (s.inf f) = s.inf (fun j => wall Y (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.inf_insert,Finset.inf_insert,wall_inf,ih]

variable {Y}

theorem Reach.many {k} (r : Reach X Y k) (s : Finset J) (f : J → Patch Y) :
    r.pre (s.inf f) = s.inf (fun j => r.pre (f j)) := by
  apply eq_of_forall_le_iff
  intro x
  rw [←r.gc, Finset.le_inf_iff, Finset.le_inf_iff]
  simp only [r.gc ..]

variable {Z M : Type} [GeneralizedBooleanAlgebra M]

theorem Sensor.loss {s} (q : Sensor Y s) (g : Country Z M) (r : Tariff (Z × Z) (X*Y))
    {Ω} (π : Finpartition Ω) (a N W b : ℝ) :
    (X*q.D).loss ⊤ (q.pulse.bad g r π a N W b) =
      q.hit (lag (W-b) ⊤) (π.parts.inf fun c => buy r (g.mark c a N) ⊔ lag W ⊤) := by
  rw [←posted,GatePulse.bad,lift_post,post_many,hit,wall_lag,wall_top,cutback,
    wall_many, Reach.many]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
