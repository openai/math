module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Arrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Bank
public import OAI.NumberTheory.Langlands.Witt.Laurent

/-!
# Striking a panel

Desk before and after the first jump. Arrow lane extrusion used at
a projective direction, starting at the struck desk.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Step

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] (s : Step n E)

def aimer : Gauge n E R →* Gauge n E R where
  toFun x e := if s.down then MGL.contragredient (x e) else x e
  map_one' := by simp; rfl
  map_mul' _ _ := by ext e; cases d : s.down <;> simp

lemma aimer_apply (x : Gauge n E R) : s.aimer x s.factor = s.aim x := rfl

lemma map_aimer (f : R →+* S) (x : Gauge n E R) :
    Gauge.map f (s.aimer x) = s.aimer (Gauge.map f x) := by
  simp only [aimer, MonoidHom.coe_mk, OneHom.coe_mk]
  cases d : s.down <;> rfl

def asc : Step n E := { s with down := false }

lemma aimer_diag (t : Rˣ) : s.aimer (s.diag t) = s.asc.diag t := by
  classical
  apply Gauge.matrix_injective
  ext e i j
  dsimp [aimer]
  cases d : s.down
  · simp [matrix_diag,asc,d]
  change Gauge.matrix ((s.diag t)⁻¹) e j i = _
  rw [← diag_rev]
  rcases eq_or_ne i j with rfl|ne
  · simp [matrix_diag,d,asc]
  · simp [matrix_diag,ne,ne.symm]

end Step

namespace Profile

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] (P : Profile n E)

@[instance_reducible]
def payor : P.Panel → Option P.Aux
  | .inl _ => none
  | .inr i => some i

def pred : (j : P.Panel) → P.Desk (P.payor j)
  | .inl i => (i.castSucc,i.castSucc)
  | .inr _ => false

def struck : (j : P.Panel) → P.Desk (P.payor j)
  | .inl i =>
      if (P.step (.inl i)).down then (i.castSucc,i.succ) else (i.succ,i.castSucc)
  | .inr _ => true

lemma sticker_struck (p : ℕ) {M : Type*} [AddCommGroup M] [Module ℚ M]
    (H : P.Panel → M) (j) :
    P.sticker p H (P.struck j) - P.sticker p H (P.pred j) = H j := by
  cases j with
  | inl i =>
    cases d : (P.step (.inl i)).down <;> simp [struck,d,pred,payor,sticker,vertexSticker_succ]
  | inr i => simp [struck,pred,payor,sticker]

abbrev shot (j : P.Panel) := P.spec (P.payor j)

/-- Insert in arrow lane. -/
def nock : (j : P.Panel) → Gauge (P.size j) (P.Factors j) R →* (P.shot j).Bank R
  | .inl i => {
      toFun x l := if (P.step (.inl i)).down = l then x else 1
      map_one' := funext fun _ => by split <;> rfl
      map_mul' _ _ := funext fun _ => by dsimp; split; rfl; exact (one_mul _).symm }
  | .inr _ => { toFun := fun x _ => x, map_one' := rfl, map_mul' := fun _ _ => rfl }

variable (j : P.Panel)

lemma map_nock (f : R →+* S) (x : Gauge (P.size j) (P.Factors j) R) :
    (P.shot j).map f (P.nock j x) = P.nock j (Gauge.map f x) := by
  cases j
  · apply funext; intro l; dsimp [BankSpec.map,nock]
    split; rfl; exact map_one _
  · rfl

open _root_.OAI.NumberTheory.Langlands.Witt
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]

/-- Modification bank to multiply on the right of struck desk. -/
def extrude (B : Gauge (P.size j) (P.Factors j) (WittVector p R)) :
    (P.shot j).Bank (Laurent p R) :=
  P.nock j (Gauge.map Laurent.of B * (P.step j).asc.diag (Laurent.pu ..))

def Extrudes (v : (P.step j).UpperIdx → R) (m : (P.shot j).Bank (Laurent p R)) : Prop :=
  ∃ B, m = P.extrude j B ∧ ∃ u : Rˣ, ∀ i,
    (Gauge.matrix B (P.step j).factor i (P.step j).headFin).coeff 0 =
      u.val * ((P.step j).wing *ᵥ v) i

lemma travelBank_struck (x : P.VertexData R) (z : P.Panel → Rˣ) :
    P.travelBank x z (P.struck j) =
      P.travelBank x z (P.pred j) * P.nock j ((P.step j).aimer (x.move z j)) := by
  cases j with
  | inl i =>
    apply funext; intro l; apply funext; intro e
    rw [Pi.mul_apply,Pi.mul_apply]
    cases d : (P.step (.inl i)).down <;> cases l <;>
      simp [payor,travelBank,load,struck,d,pred,nock,Step.aimer,x.travel_succ]
  | inr i =>
    change _ = 1 * _
    rw [one_mul]
    rfl

lemma travelBank_struck_witt
    (x : P.VertexData (WittVector p R)) :
    P.travelBank (VertexData.map Laurent.of x) (fun _ => Laurent.pu ..) (P.struck j) =
      P.travelBank (VertexData.map Laurent.of x) (fun _ => Laurent.pu ..) (P.pred j) *
        P.extrude j ((P.step j).aimer (x.before j)) := by
  rw [travelBank_struck,VertexData.move,map_mul,extrude]
  rw [Step.aimer_diag,VertexData.before_map,Step.map_aimer]

end Profile

namespace Tags.Framed

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {P : Profile n E} {D : Tags P R S} (x : D.Framed)

/-- Arrow lane transition after preposing the oriented frame. -/
lemma bank_struck (j : P.Panel) :
    x.bank (P.struck j) = x.bank (P.pred j) *
      P.nock j (Gauge.map (algebraMap R S) ((P.step j).aimer (x.data.before j))) *
      P.nock j ((P.step j).asc.diag (D.z j)) := by
  rw [bank_eq,bank_eq,P.travelBank_struck,Profile.VertexData.move,
      map_mul (P.step j).aimer,map_mul,Step.aimer_diag,
      Profile.VertexData.before_map,Step.map_aimer]
  simp only [mul_assoc]

end Tags.Framed
end OAI.NumberTheory.Langlands.LatticeModifications
