/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Chauffeur
public import OAI.NumberTheory.RankCircuits.Crystal.Convoy
public import OAI.NumberTheory.RankCircuits.VF.Pool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)


/-- Pool prime membership. -/
abbrev Stop (s : Slot) (p : HPrime) := p ∈ z.main.hits s hiSlot

@[internal] def Fueled (s : Slot) (w : z.main.Cabs) := ∀ p, z.Stop s p → w.Ignites p

variable {s : Slot} (l : Low s)
include l

lemma stop_harbor {p} (hp : z.Stop s p) : Harbor z.E p := by
  refine ⟨z.pool_test l hp, ?_⟩
  have h : (p.nat : ℝˢ) ≤ Q 20000001 := (z.pool_hits_num l hp).2
  xtrop +cash

lemma stop_unram (p) (hp : z.Stop s p) : ¬ z.k.Ram p := by
  have t := z.pool_test l hp
  intro r
  have b := z.staff.ram p r
  standardize with t b
  exact t.1 b

omit l
@[internal] def Street (s : Slot) (u : Roving z.E) :=
  ∀ p, z.Stop s p → Poised p u

namespace Street
variable {z} {u v : Roving z.E}
lemma mobile (h : z.Street s u) : z.Fueled s (z.mobile u) :=
  fun _p hp => z.mobile_ignites (h _ hp)

lemma one : z.Street s 1 := fun _ _ => .one _ _

lemma mul (h : z.Street s u) (g : z.Street s v) : z.Street s (u*v) :=
  fun _ hp => (h _ hp).mul (g _ hp)

lemma counter' (h : z.Street s u) : z.Street s (counter u) := fun _ hp => (h _ hp).counter'
end Street

variable [PlaceAPI]

/-- Pool action from a cab in low coordinates. -/
abbrev poolDrive (s : Slot) (w : z.main.Cabs) : (z.Pool s).Aut :=
  (z.Pool s).act (z.main.convoy s hiSlot w)

@[legal] theorem legal_poolDrive : Legal z.poolDrive := by unfold poolDrive; legal

variable {w w' : z.main.Cabs}
include l

lemma poolDrive_one : z.poolDrive s 1 = 1 := by
  rw [poolDrive,z.main.convoy_one (z.stop_unram l)]
  exact (z.Pool s).act_one

lemma poolDrive_mul (h : z.Fueled s w) (g : z.Fueled s w') :
    z.poolDrive s (w*w') = z.poolDrive s w * z.poolDrive s w' := by
  rw [poolDrive,z.main.convoy_mul (z.stop_unram l) h g]
  exact (z.Pool s).act_mul ..

lemma poolDrive_congr (h : z.Fueled s w) (g : z.Fueled s w')
    (e : ∀ p, z.Stop s p → ∀ i : z.k.Iris, i.p = p → ∀ σ, w i σ = w' i σ) :
    z.poolDrive s w = z.poolDrive s w' :=
  congrArg (z.Pool s).act (z.main.convoy_congr (z.stop_unram l) h g e)

omit l
abbrev poolOp (s : Slot) (u : Roving z.E) : (z.Pool s).Aut :=
  z.poolDrive s (z.mobile u)

abbrev poolAct (s : Slot) (A : ActorMat z.E) : (z.Pool s).Aut :=
  z.poolDrive s (Cab.vert (z.mainActor A))

@[legal] theorem legal_poolOp : Legal z.poolOp := by unfold poolOp; legal
@[legal] theorem legal_poolAct : Legal z.poolAct := by unfold poolAct; legal

variable {u v : Roving z.E}
include l
lemma poolOp_one : z.poolOp s 1 = 1 := by rw [poolOp,mobile_one,z.poolDrive_one l]

lemma poolOp_mul (h : z.Street s u) (g : z.Street s v) :
    z.poolOp s (u*v) = z.poolOp s u * z.poolOp s v := by
  unfold poolOp; rw [mobile_mul,z.poolDrive_mul l h.mobile g.mobile]

lemma poolOp_congr (h : z.Street s u) (g : z.Street s v)
    (e : ∀ p, z.Stop s p → ∀ i : z.k.Iris, i.p = p → u i = v i) :
    z.poolOp s u = z.poolOp s v :=
  z.poolDrive_congr l h.mobile g.mobile fun p hp i ie _ => by
    rw [mobile_apply,mobile_apply,e p hp i ie]

lemma poolOp_counter (h : z.Street s u) :
    z.poolOp s (counter u) = (z.poolOp s u)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← z.poolOp_mul l h.counter' h, ← z.poolOp_one l]
  refine z.poolOp_congr l (h.counter'.mul h) .one fun p hp i ie => ?_
  rw [roving_mul, counter_apply,roving_one,(h p hp i ie).1.inv_mul]

end OAI.NumberTheory.RankCircuits.Archive
