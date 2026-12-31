module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajSpec
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

/-!
# Desk frames

Bank operations; reading at any desk. Travel and trip passages as
bank elements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BankSpec

variable (s : BankSpec) {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def map (f : R →+* S) : s.Bank R →* s.Bank S where
  toFun u b := Gauge.map f (u b)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

def shift (σ : Equiv.Perm s.Wire) (f : R →+* S) : s.Bank R →* s.Bank S where
  toFun u b := Gauge.shiftMap σ f (u b)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul ..

lemma map_comp (f : R →+* S) (g : S →+* T) (x : s.Bank R) :
    s.map (g.comp f) x = s.map g (s.map f x) := rfl

lemma shift_comp (σ τ : Equiv.Perm s.Wire) (f : R →+* S) (g : S →+* T) (x : s.Bank R) :
    s.shift (τ * σ) (g.comp f) x = s.shift τ g (s.shift σ f x) := rfl

lemma shift_one (f : R →+* S) :
    s.shift 1 f = s.map f := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.BankSpec

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

variable {n : ℕ} {E : Type} (P : Profile n E) {R S : Type} [CommRing R] [CommRing S]

/-- Wire action in a summand. -/
def wind (σ : Equiv.Perm E) : ∀ b, Equiv.Perm (P.spec b).Wire
  | none => σ
  | some _ => 1

lemma wind_pow (σ : Equiv.Perm E) (b) (D : ℕ) (h : σ ^ D = 1) :
    (P.wind σ b)^D = 1 := by
  cases b with
  | none => exact h
  | some _ => exact one_pow _

/-- From vertex frames and auxiliary frames to desk readings. -/
def load (v : P.Vertex → Gauge n E R)
    (a : (i : P.Aux) → Gauge (P.dim i+1) Unit R) :
    {b : Option P.Aux} → P.Desk b → (P.spec b).Bank R
  | none, d => fun
    | false => v d.1
    | true => fun e => MGL.contragredient (v d.2 e)
  | some i, d => if d then fun _ e => MGL.contragredient (a i e) else 1

/-- Origin multiplication: only acts in main. -/
def fromZero (b : Option P.Aux) : Gauge n E R →* (P.spec b).Bank R :=
  match b with
  | none => {
      toFun v := fun
        | false => v
        | true => fun e => MGL.contragredient (v e)
      map_one' := by
        funext x; cases x
        · rfl
        · funext e; exact map_one MGL.contragredient
      map_mul' _ _ := by
        funext x; cases x
        · rfl
        · funext e; exact map_mul MGL.contragredient .. }
  | some _ => 1

def tripBank (v : P.VertexData R) (z : P.Panel → Rˣ) (b) :
    (P.spec b).Bank R :=
  P.fromZero b (v.trip z)

def travelBank (v : P.VertexData R) (z : P.Panel → Rˣ)
    {b} (d : P.Desk b) : (P.spec b).Bank R :=
  P.load (v.travel z) (fun i => v.move z (.inr i)) d

lemma shift_fromZero (σ : Equiv.Perm E) (f : R →+* S) (b) (x : Gauge n E R) :
    (P.spec b).shift (P.wind σ b) f (P.fromZero b x) =
      P.fromZero b (Gauge.shiftMap σ f x) := by
  cases b with
  | none => funext t; cases t <;> rfl
  | some i => exact map_one ((P.spec (some i)).shift ..)

lemma map_fromZero (f : R →+* S) (b) (x : Gauge n E R) :
    (P.spec b).map f (P.fromZero b x) =
      P.fromZero b (Gauge.map f x) := by
  simpa only [show P.wind 1 b = 1 by cases b <;> rfl, BankSpec.shift_one]
    using! P.shift_fromZero 1 f b x

lemma map_load (f : R →+* S) (v : P.Vertex → Gauge n E R)
    (a : (i : P.Aux) → Gauge (P.dim i+1) Unit R) {b} (d : P.Desk b) :
    (P.spec b).map f (P.load v a d) =
      P.load (fun i => Gauge.map f (v i)) (fun i => Gauge.map f (a i)) d := by
  cases b with
  | none => funext t; cases t <;> rfl
  | some i =>
    cases d
    · exact map_one ((P.spec (some i)).map f)
    · rfl

variable (f : R →+* S) (v : P.VertexData R) (z : P.Panel → Rˣ)

lemma map_tripBank (b) :
    (P.spec b).map f (P.tripBank v z b) =
      P.tripBank (VertexData.map f v) (fun i => Units.map f.toMonoidHom (z i)) b := by
  rw [tripBank, map_fromZero, VertexData.map_trip]; rfl

lemma map_travelBank {b} (d : P.Desk b) :
    (P.spec b).map f (P.travelBank v z d) =
      P.travelBank (VertexData.map f v) (fun i => Units.map f.toMonoidHom (z i)) d := by
  simp only [travelBank, map_load, VertexData.map_travel]
  congr 1
  exact funext fun i => VertexData.map_move v z f (.inr i)

end OAI.NumberTheory.Langlands.LatticeModifications.Profile

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

variable {n : ℕ} {E : Type} {P : Profile n E} {R S : Type} [CommRing R] [CommRing S]
  [Algebra R S] {D : Tags P R S} (x : D.Framed)

def bank {b} (d : P.Desk b) : (P.spec b).Bank S :=
  P.load x.latFrame x.auxFrame d

lemma bank_eq {b} (d : P.Desk b) :
    x.bank d = P.fromZero b (D.F x.close) *
      P.travelBank (Profile.VertexData.map (algebraMap R S) x.data) D.z d := by
  cases b with
  | none =>
    funext t
    cases t
    · rfl
    · funext e
      exact map_mul MGL.contragredient ..
  | some i =>
    exact (one_mul _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed
