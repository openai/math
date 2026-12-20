/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Classical

set_option synthInstance.maxSize 4096

variable (z : Station)

@[internal] def ReadyPilot (A : z.branch) : Prop :=
  z.priceB A ≤ z.d.v ∧ (∀ σ, z.Full (A σ))

@[internal,trop_unfold] def PilotMode (m : Mode) : Prop :=
  |z.load m.shift| ≤ z.d.v

lemma PilotMode.valid {z : Station} {m} (h : z.PilotMode m) : z.Valid m := by trop

lemma ReadyPilot.cheap {z : Station} {A} (h : z.ReadyPilot A) : z.CheapB A := by trop [h.1]


section

def pilot (s : Slot) (A : z.branch) : (z.X s).Aut :=
  if h : z.Live s ∧ z.ReadyPilot A then ⟨z.br s A,z.br_full h.1 h.2.cheap h.2.2⟩ else 1

@[legal] theorem legal_readyPilot : Legal z.ReadyPilot := by
  apply IsPredicate.legal
  unfold IsPredicate
  standardize
  exact ⟨_,fun _ => Iff.rfl⟩

@[legal] theorem legal_pilot : Legal z.pilot := by unfold pilot; legal

lemma pilot_hom {s : Slot} {A : z.branch} (hs : z.Live s) (hA : z.ReadyPilot A) :
    (z.pilot s A).hom = z.br s A := by rw [pilot, dite_eq_left ⟨hs,hA⟩]

end


@[internal] def ReadyPilotY (s : Slot) (p : HPrime) (m : Mode) (A : z.localMat p) : Prop :=
  z.Flies s p m m A ∧ ∃ B, z.Flies s p m m B ∧ A * B = 1


@[internal] private def checkWord (P : z.Passports) (s : Slot) (p : HPrime) (m n : Mode)
    (A : z.localMat p) : Prop :=
  ★(P s p m n A)

@[legal] theorem legal_readyPilotY : Legal z.ReadyPilotY := by
  obtain ⟨P,h⟩ : ∃ P : z.Passports,
      ∀ s p m n A, checkWord z P s p m n A ↔ z.ReadyPilotY s p m A := by
    standardize; exact ⟨_,fun _ _ _ _ _ => Iff.rfl⟩
  rw [show z.ReadyPilotY = (fun s p m A => checkWord z P s p m m A) by
      funext; rw [h]]
  legal

lemma fly_bijective_of_readyPilotY {s : Slot} {p : HPrime} {m : Mode} {A : z.localMat p}
    (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) (hA : z.ReadyPilotY s p m A) :
    (z.fly s p m m A).Bijective := by
  obtain ⟨ha,B,hb,e⟩ := hA
  refine Hom.Surjective.bijective ?_ le_rfl
  intro u y
  exact ⟨z.fly s p m m B y,by
    rw [← Hom.comp_apply, ← z.fly_mul hs hp hm hm hm ha hb,e,z.fly_one hs hp hm,Hom.id_apply]⟩

def pilotY (s : Slot) (p : HPrime) (m : Mode) (A : z.localMat p) : (z.Y s p m).Aut :=
  if h : z.Live s ∧ z.Has p ∧ z.PilotMode m ∧ z.ReadyPilotY s p m A then
    ⟨z.fly s p m m A,z.fly_bijective_of_readyPilotY h.1 h.2.1 h.2.2.1.valid h.2.2.2⟩
  else 1

@[legal] theorem legal_pilotY : Legal z.pilotY := by unfold pilotY; legal

lemma pilotY_hom {s : Slot} {p : HPrime} {m : Mode} {A : z.localMat p}
    (hs : z.Live s) (hp : z.Has p) (hm : z.PilotMode m) (hA : z.ReadyPilotY s p m A) :
    (z.pilotY s p m A).hom = z.fly s p m m A := by rw [pilotY,dite_eq_left ⟨hs,hp,hm,hA⟩]

end OAI.NumberTheory.RankCircuits.Square.Station
