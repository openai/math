module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Lantern.Still

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

open NSA Igneous Harp
variable {E : EC.Env}

namespace Igneous.Rack
open Spectral
variable {r : Rack} {j : EC.Job E}

def cutRows (P : r.Row → Prop) (x : r.Registry j) : r.Registry j := by
  classical
  exact fun i => if P i.1 then x i else 0

def rowColor (P : r.Row → Prop) (x : r.ToneSpace j) : r.ToneSpace j :=
  (x.1,cutRows P x.2)

theorem rowColor_eq_iff (P : r.Row → Prop) (x y : r.ToneSpace j) :
    rowColor P x = rowColor P y ↔ x.1 = y.1 ∧ (∀ i : r.Axis, P i.1 → x.2 i = y.2 i) := by
  rw [rowColor, rowColor, Prod.mk.injEq, funext_iff]
  exact and_congr_right fun _ => forall_congr' fun i => by by_cases h : P i.1 <;> simp [cutRows,h]

private theorem carrier {G K L B : Type} [AddCommGroup G] {_ft : Fintype G}
    [Field K] [CharZero K] [DecidableEq L] {s : Shift G L B} {χ : EC.Bichar G K}
    {u : B × G → K} {a b} (h : s.mat χ u a b ≠ 0)
    (p : G → G) (hx : χ.Perfect) (e : ∀ x z, χ (p x) z = 1 * χ x (p z))
    (d : ∀ c x, u (c,x) = u (c,p x)) :
    ∃ x, a = s.go (p x) b := by
  rw [Shift.row_affine (v:=fun x => u (s.color a,x)) hx hx p p (fun _ => 1) e (d _)] at h
  obtain ⟨x,_,k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at k
  · exact ⟨x,by assumption⟩
  · contradiction

private theorem supports (P : r.Row → Prop) (u : r.Line j)
    (d : ∀ x y, rowColor P x = rowColor P y → u x = u y)
    (a b : r.Actor j) (h : play u a b ≠ 0) :
    ∃ s : r.Stroke j, (∀ c (i : r.Axis), ¬ P i.1 → s c i = 0) ∧ a = actorShift s b := by
  let : DecidableEq (r.Actor j) := Classical.typeDecidableEq _
  have e (x z : r.Registry j) :
      r.pitch j (cutRows P x) z = 1 * r.pitch j x (cutRows P z) := by
    simp only [one_mul,pitch,EC.Bichar.pi_apply]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases v : P i.1 <;> simp [cutRows,v]
  rw [play_eq] at h
  obtain ⟨x,t⟩ := carrier h (cutRows P) (r.pitch_perfect j) e
    (fun _ _ => d _ _ ((rowColor_eq_iff ..).mpr ⟨rfl,fun i hi => (ite_eq_left hi).symm⟩))
  exact ⟨fun _ => cutRows P x,fun _ i hi => ite_eq_right hi,t⟩

end Igneous.Rack

@[internal] def Igneous.OnRows (P : IPred Row) (x : Stroke E) :=
  ∀ b i, ifst i ∉ P → x b i = 0

namespace Harp

@[internal] def rowColor (E : EC.Env) (P : IPred Row) : ToneSpace E ⟶ᵢ ToneSpace E :=
  ★(Rack.rowColor P)

theorem rowColor_eq_iff (P : IPred Row) (x y : ToneSpace E) :
    rowColor E P x = rowColor E P y ↔
      ifst x = ifst y ∧ (∀ i : Axis, ifst i ∈ P → isnd x i = isnd y i) := by
  standardize
  exact Rack.rowColor_eq_iff ..

theorem Dyed.supports {P} {u : Line E} (d : Dyed (rowColor E P) u)
    {a b} (h : play u a b ≠ 0) :
    ∃ s, OnRows P s ∧ a = actorShift s b := by
  standardize with d h
  exact Rack.supports P u d _ _ h

end Harp

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt
open scoped Rack
set_option linter.unusedSectionVars false

variable (z : Archive) [z.Ukulele] [z.Printer]
variable {B C : Obj.{0}}
open Hearth

variable [z.Weld] {z} {p : Permit} {Y : z.Z.Pt}

private theorem fix_after (h : z.Node p Y) {f g : z.Z.Aut}
    (m : ∀ d, p.Allows d → ∀ X, z.harp.cost d (f X) = z.harp.cost d X)
    (n : ∀ d, p.Allows d → ∀ X, z.harp.cost d (g X) = z.harp.cost d X)
    (e : g (f z.seed) = f z.seed) :
    g (f Y) = f Y := by
  suffices (f⁻¹ * g * f) Y = Y by simpa [Arena.Obj.Iso.mul_apply] using congrArg f this
  refine h.aut _ (fun d a X => ?_) ?_
  · rw [← m d a ((f⁻¹ * g * f) X)]
    simp [Arena.Obj.Iso.mul_apply,m d a,n d a]
  · simp [Arena.Obj.Iso.mul_apply,e]

theorem Node.mellow_perm (h : z.Node p Y) (P : IPred Row) (q : HPerm (Actor z.E))
    (m : ∀ r, r ∈ p.rows → Parallel r q)
    (key : ∀ s : Stroke z.E, OnRows P s → ∀ a,
      z.seedCast (q⁻¹ (actorShift s a)) = z.seedCast (q⁻¹ a)) :
    z.Mellow (rowColor z.E P) (z.permActor q Y) := by
  intro u v d
  refine fix_after h (fun _ a => z.cost_parallel a m)
    (fun _ _ => z.silent (z.mute_dense _) v) ?_
  rw [seed,Weld.perm]
  refine z.driveActor_enact v.audition ?_
  intro a b k
  obtain ⟨s,u',rfl⟩ := d.supports k
  rw [shuffleCast_apply,shuffleCast_apply]
  exact key s u' b

end Archive
end OAI.NumberTheory.RankCircuits
