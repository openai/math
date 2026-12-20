module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Crystal.Motorway
public import OAI.NumberTheory.RankCircuits.Crystal.Shellac

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA
lemma pm_flip (k : NF) {I : Obj.{0}} [HFinite I] (f : HPerm I) :
    k.pm f⁻¹ = (k.pm f)⁻¹ :=
  (linv_full (by rw [← pm_mul, inv_mul_cancel, pm_one])).2.symm
end OAI.NumberTheory.RankCircuits.Square.NF
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Square
variable {E : EC.Env}

/-- Constant vertical as a Roving operator. -/
@[internal] def fixedCar (A : ActorMat E) : Roving E := opack fun _ => A
lemma fixedCar_apply (A : ActorMat E) (i) : fixedCar A i = A := by standardize; rfl

lemma Varnish.poised {p} (hp : Harbor E p) {A : ActorMat E} (h : Varnish E A) :
    Poised p (fixedCar A) :=
  fun i e => by rw [fixedCar_apply]; exact (h.2.2 i.p (e.symm ▸ hp)).neutral

/-- Family of actor permutations at places. -/
abbrev Rally (E : EC.Env) := Arr (Irises E) (HPerm (Actor E))

@[internal] def patrol (f : Rally E) : Roving E := opack fun i => (field E).pm (f i)
lemma patrol_apply (f : Rally E) (i) : patrol f i = (field E).pm (f i) := by standardize; rfl

@[legal] theorem legal_patrol : Legal (@patrol E) := by
  have h : IsInternal (@patrol E) := by is_internal
  exact h.legal

lemma patrol_poised {p} (hp : Harbor E p) (f : Rally E) :
    Poised p (patrol f) :=
  fun i e => by rw [patrol_apply]; exact ((varnish_pm E _).2.2 i.p (e.symm ▸ hp)).neutral

end OAI.NumberTheory.RankCircuits.Igneous

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) {s : Slot} (l : Low s)
include l in
lemma street_fixed {A} (h : Varnish z.E A) : z.Street s (fixedCar A) :=
  fun _ hp => h.poised (z.stop_harbor l hp)

include l in
lemma street_patrol (f) : z.Street s (patrol f) :=
  fun _ hp => patrol_poised (z.stop_harbor l hp) f

variable [PlaceAPI]

lemma poolOp_fixed (A) : z.poolOp s (fixedCar A) = z.poolAct s A :=
  congrArg (z.poolDrive s) <| Cab.ext fun _ _ => by rw [mobile_apply,fixedCar_apply,Cab.vert_apply]

/-- Action of a place-adaptive actor permutation. -/
abbrev rally (s : Slot) (f : Rally z.E) : (z.Pool s).Aut :=
  z.poolOp s (patrol f)

/-- Action of a vertical actor permutation. -/
abbrev poolPerm (s : Slot) (σ : HPerm (Actor z.E)) : (z.Pool s).Aut :=
  z.poolAct s (z.k.pm σ)

/-- Marker action on pool. -/
abbrev poolMotion (s : Slot) (m : Move) : (z.Pool s).Aut :=
  z.poolPerm s (moveActor z.E m)

@[legal] theorem legal_rally : Legal z.rally := by unfold rally; legal
@[legal] theorem legal_poolPerm : Legal z.poolPerm := by unfold poolPerm; legal
@[legal] theorem legal_poolMotion : Legal z.poolMotion := by unfold poolMotion; legal

/-- Certificate for placewise calculations. -/
def Badge {s : Slot} (a : (z.Pool s).Aut) (f : z.k.Iris → ActorMat z.E) :=
  Low s ∧ ∃ u, z.Street s u ∧ z.poolOp s u = a ∧ ∀ i : z.k.Iris, z.Stop s i.p → u i = f i

namespace Badge
variable {z} {a b : (z.Pool s).Aut} {f g : z.k.Iris → ActorMat z.E}

lemma mul (h : z.Badge a f) (k : z.Badge b g) :
    z.Badge (a*b) (fun i => f i * g i) := by
  obtain ⟨l,u,hu,rfl,eu⟩ := h
  obtain ⟨-,v,hv,rfl,ev⟩ := k
  exact ⟨l,_,hu.mul hv,z.poolOp_mul l hu hv,fun i e => by rw [roving_mul,eu i e,ev i e]⟩

lemma inv (h : z.Badge a f) : z.Badge a⁻¹ (fun i => (f i)⁻¹) := by
  obtain ⟨l,u,hu,rfl,eu⟩ := h
  exact ⟨l,_,hu.counter',z.poolOp_counter l hu,fun i e => by rw [counter_apply,eu i e]⟩

lemma eq (h : z.Badge a f) (k : z.Badge b g)
    (e : ∀ i : z.k.Iris, z.Stop s i.p → f i = g i) : a = b := by
  obtain ⟨l,u,hu,rfl,eu⟩ := h
  obtain ⟨-,v,hv,rfl,ev⟩ := k
  refine z.poolOp_congr l hu hv ?_
  rintro _ hp i rfl
  rw [eu i hp,ev i hp,e i hp]

end Badge

include l in
lemma badge_one : z.Badge (1 : (z.Pool s).Aut) (fun _ => 1) :=
  ⟨l,1,.one,z.poolOp_one l,fun _ _ => roving_one _⟩

include l in
lemma badge_poolOp {u} (h : z.Street s u) : z.Badge (z.poolOp s u) fun i => u i :=
  ⟨l,u,h,rfl,fun _ _ => rfl⟩

include l in
lemma badge_poolAct {A} (h : Varnish z.E A) : z.Badge (z.poolAct s A) (fun _ => A) :=
  ⟨l,fixedCar A,z.street_fixed l h,z.poolOp_fixed _,fun _ _ => fixedCar_apply ..⟩

/-- Badge in terms of permutations. -/
def Sticker {s : Slot} (a : (z.Pool s).Aut) (f : z.k.Iris → HPerm (Actor z.E)) :=
  z.Badge a (fun i => z.k.pm (f i))

namespace Sticker
variable {z} {a b : (z.Pool s).Aut} {f g : z.k.Iris → HPerm (Actor z.E)}

lemma badge (h : z.Sticker a f) : z.Badge a (fun i => z.k.pm (f i)) := h

lemma mul (h : z.Sticker a f) (k : z.Sticker b g) :
    z.Sticker (a*b) (fun i => f i * g i) := by
  simp only [Sticker,NF.pm_mul]
  exact h.badge.mul k.badge

lemma inv (h : z.Sticker a f) : z.Sticker a⁻¹ (fun i => (f i)⁻¹) := by
  simp only [Sticker,NF.pm_flip]
  exact h.badge.inv

lemma eq (h : z.Sticker a f) (k : z.Sticker b g) (e : ∀ i : z.k.Iris, z.Stop s i.p → f i = g i) :
    a = b :=
  h.badge.eq k.badge fun i hp => by rw [e i hp]

lemma commute (h : z.Sticker a f) (k : z.Sticker b g)
    (e : ∀ i : z.k.Iris, z.Stop s i.p → Commute (f i) (g i)) :
    Commute a b :=
  (h.mul k).eq (k.mul h) fun i hp => (e i hp).eq

end Sticker

include l
lemma sticker_one : z.Sticker (1 : (z.Pool s).Aut) (fun _ => 1) := by
  simp only [Sticker,NF.pm_one]
  exact z.badge_one l

lemma sticker_poolPerm (f) : z.Sticker (z.poolPerm s f) (fun _ => f) :=
  z.badge_poolAct l (varnish_pm ..)

lemma sticker_poolMotion (m) : z.Sticker (z.poolMotion s m) (fun _ => moveActor z.E m) :=
  z.sticker_poolPerm l _

lemma sticker_rally (f) : z.Sticker (z.rally s f) (fun i => f i) :=
  ⟨l,patrol f,z.street_patrol l f,rfl,fun _ _ => patrol_apply ..⟩

lemma poolMotion_one : z.poolMotion s 1 = 1 :=
  (z.sticker_poolMotion l _).eq (z.sticker_one l) fun _ _ => moveActor_one _

lemma poolMotion_mul (m n) :
    z.poolMotion s (m*n) = z.poolMotion s m * z.poolMotion s n :=
  (z.sticker_poolMotion l _).eq ((z.sticker_poolMotion l _).mul (z.sticker_poolMotion l _))
    fun _ _ => moveActor_mul ..

end OAI.NumberTheory.RankCircuits.Archive
