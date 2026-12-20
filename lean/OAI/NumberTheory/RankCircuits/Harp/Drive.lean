/- Changed for OAI.NumberTheory.EllipticRank: convolution receiver action via Ukulele class. -/
module

public import OAI.NumberTheory.RankCircuits.Tunnel.Deck
public import OAI.NumberTheory.RankCircuits.Archive.Lift
public import OAI.NumberTheory.RankCircuits.Archive.ClonePM
public import OAI.NumberTheory.RankCircuits.Igneous.Huge
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous
set_option synthInstance.maxSize 4096

namespace Square.NF

variable {k : NF} {I J : Obj.{0}} [i : HFinite I] [HFinite J]

/-- Full and priced absolutely at heightS. -/
structure Audition (A : k.mat I I) : Prop where
  full : Full A
  mod : heightS.Mod (price A)

theorem Audition.mul {A B : k.mat I I} (a : Audition A) (b : Audition B) :
    Audition (A * B) := by
  refine ⟨?_, by trop [price_mul A B,price_nonneg (A*B),a.mod,b.mod]⟩
  have af := a.full
  have bf := b.full
  standardize with i af bf; classical
  let := Fintype.ofFinite I
  rw [Matrix.mulVec_injective_iff_isUnit] at af bf ⊢
  exact af.mul bf

theorem audition_pm (k : NF) (f : HPerm I) : Audition (k.pm f) :=
  ⟨k.full_pm f, by rw [k.price_pm]; trop⟩

theorem audition_one (k : NF) : Audition (1 : k.mat I I) := by
  rw [← k.pm_one]
  exact k.audition_pm _

theorem Clones.price_mod {F : k.mat I I → k.mat J J} (c : Clones F) {A}
    {g : Scale} (h : g.Mod (NF.price A)) : g.Mod (NF.price (F A)) := by
  trop [c.price A,price_nonneg (F A)]

theorem Clones.audition {F : k.mat I I → k.mat J J} (c : Clones F) {A}
    (h : Audition A) : Audition (F A) :=
  ⟨c.full h.full,c.price_mod h.mod⟩

theorem Audition.awaken {E : EC.Env} {A : ActorMat E} (h : Audition A) :
    Audition (awaken E A) := (awaken_clone E).audition h

end Square.NF

namespace Archive

open HX Arena

variable (z : Archive)

class Ukulele where
  packed : ActiveMat z.E → z.Z.carrier.End
  legal_packed : Legal packed
  packed_zero : packed 0 = 0
  packed_one : packed 1 = 1
  packed_add {A B} : heightS.Mod (NF.price A) → heightS.Mod (NF.price B) →
    packed (A+B) = packed A + packed B
  packed_mul {A B} : heightS.Mod (NF.price A) → heightS.Mod (NF.price B) →
    packed (A*B) = packed A * packed B
  /-- Same action as `ver` at the stated observations under a relative price condition. -/
  packed_eq_ver {o : Obs z.main.G} {A} :
    hiSlot.mu ≼ₐ[o.q.v] o.unit.val →
    NF.price A / z.main.n ≺ₐ[o.q.v] hiSlot.mu →
    ∀ x : z.Z.carrier.El o,
    packed A x = z.main.ver hiSlot (z.mainLift A) x
  pilotZ : ActiveMat z.E → z.Z.carrier.Aut
  legal_pilotZ : Legal pilotZ
  pilotZ_hom {A} : NF.Audition A → (pilotZ A).hom = packed A

attribute [legal] Ukulele.legal_packed Ukulele.legal_pilotZ
export Ukulele (packed legal_packed packed_zero packed_one packed_add packed_mul
  packed_eq_ver pilotZ legal_pilotZ pilotZ_hom)

variable [z.Ukulele]

@[simp] theorem pilotZ_one : z.pilotZ 1 = 1 := by
  apply HX.Obj.Iso.hom_injective
  rw [z.pilotZ_hom (NF.audition_one _)]
  exact z.packed_one

theorem pilotZ_mul {A B : ActiveMat z.E} (a : NF.Audition A) (b : NF.Audition B) :
    z.pilotZ (A*B) = z.pilotZ A * z.pilotZ B := by
  apply HX.Obj.Iso.hom_injective
  rw [HX.Obj.Iso.hom_mul,z.pilotZ_hom a,z.pilotZ_hom b,z.pilotZ_hom (a.mul b)]
  exact z.packed_mul a.mod b.mod

def driveAux (A : ActiveMat z.E) : z.Z.Aut := z.Z.act (z.pilotZ A)

@[legal] theorem legal_driveAux : Legal z.driveAux := by unfold driveAux; legal

@[simp] theorem driveAux_one : z.driveAux 1 = 1 := by simp [driveAux]

theorem driveAux_mul {A B : ActiveMat z.E} (a : NF.Audition A) (b : NF.Audition B) :
    z.driveAux (A*B) = z.driveAux A * z.driveAux B := by
  simp only [driveAux,z.pilotZ_mul a b]
  exact Arena.Obj.act_mul (V := z.Z) _ _

def driveActor (A : ActorMat z.E) : z.Z.Aut := z.driveAux (awaken z.E A)

@[legal] theorem legal_driveActor : Legal z.driveActor := by unfold driveActor; legal

@[simp] theorem driveActor_one : z.driveActor 1 = 1 := by
  rw [driveActor,(awaken_clone z.E).one,driveAux_one]

theorem driveActor_mul {A B : ActorMat z.E} (a : NF.Audition A) (b : NF.Audition B) :
    z.driveActor (A*B) = z.driveActor A * z.driveActor B := by
  rw [driveActor,(awaken_clone z.E).mul]
  exact z.driveAux_mul a.awaken b.awaken

end Archive
end OAI.NumberTheory.RankCircuits
