module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Discrete
public import OAI.NumberTheory.Transcendence.Deep.Tray.U
public import OAI.NumberTheory.Transcendence.Eff.Bounds

/-!
# Effectivity of universal trays (interface)

We need this for *integral* cochain certificates in period comparison
(zero PD ideal on the coefficient ring, arbitrary log on geometry).
Even though the certificates are about images/lattices after rational
comparison, the integral complex here is constructed directly.

* `plData`: enumeration, semidecision of equality, operations.
* `trayFrameData`: likewise, including semidecision of filtration
  membership. We don't package divided powers into this task.
* `uData`: inputs (basic base R).
* `univData`: output, `trayFrameData` plus maps producing base elements
  and lifts x.
* `EffectiveU.univ`, `EffectiveU.map`: main API, assembly node.

To fix a natural representation of the universal tray over a basic
base, use its universal property. One has to know how to evaluate an
element in any model, given the operations there and generator images.
Thus, for example, concrete expressions in tray operations on
computable inputs supply names.

The main API is at universe 0.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Tray

instance repPiece (A : GA) [ERep A] (i : ℤ) : ERep (A.Piece i) :=
  .via GA.Piece.val

@[effect] lemma can_piece_val :
    Can (ALL (A : GA) [ERep A] (i : ℤ), INPUT x : A.Piece i,
      getE x.val) := by
  eff_intro' A i (x,h)
  eff_apply h

@[effect] lemma can_piece_mk :
    Can (ALL (A : GA) [ERep A] (i : ℤ), INPUT x : A, ALL h, getE (⟨x,h⟩ : A.Piece i)) := by
  eff_intro' A i (x,h) _
  eff_apply h

/-! ## ENat -/

instance repENat : ERep ℕ∞ := inferInstanceAs (ERep (WithTop ℕ))

@[effect] lemma eff_enat_top : Can (getE (⊤ : ℕ∞)) := by
  eff_change getE (⊤ : WithTop ℕ)
  eff

@[effect] lemma eff_enat_coe : Eff (fun n : ℕ => (n : ℕ∞)) := by
  eff_intro n
  eff_change getE (WithTop.some n)
  eff

@[effect] lemma eff_enat_le : Can (decLeE ℕ∞) := by
  eff_change decLeE (WithTop ℕ)
  eff

/-! ## Tasks -/

def gaData (A : GA) [ERep A] : ETask :=
  enumRing A ∧ₑ getE ⇑A.sign ∧ₑ
    (INPUT (i : ℤ) (x : A), semi (x ∈ A.deg i))

def cdgaData (A : CDGA) [ERep A] : ETask :=
  gaData A ∧ₑ getE ⇑A.d

def trayFrameData (T : Frame) [ERep T] : ETask :=
  cdgaData T ∧ₑ (INPUT (i : ℕ) (x : T), semi (x ∈ T.F i))

def plData (P : PLRing) [ERep P.A] [ERep P.M] : ETask :=
  enumRing P.A ∧ₑ mulOps P.M ∧ₑ semiEqE P.M ∧ₑ enumerate P.M ∧ₑ getE ⇑P.α

section
variable (T : Tray) [ERep T] [ERep T.log.M]

def pdTask : ETask :=
  INPUT (n : ℕ) (x : T.deg0), ALL _ : x ∈ T.J, getE (T.pd n x)

def unitTask : ETask :=
  ALL u : T.deg0ˣ, getE u.val ⟶ₑ getE u.inv ⟶ₑ getE (T.isLog.unit u)

def ratioTask : ETask :=
  INPUT m n : T.log.M, ALL h : T.redM m = T.redM n, getE (T.ratio h)

/-- Operations needed for Church names. -/
def trayOps : ETask :=
  (ringOps T ∧ₑ getE ⇑T.sign ∧ₑ getE ⇑T.d) ∧ₑ
  (mulOps T.log.M ∧ₑ getE ⇑T.log.α ∧ₑ getE T.dlog) ∧ₑ
  pdTask T ∧ₑ getE T.invOneAdd ∧ₑ unitTask T ∧ₑ ratioTask T

end

section
variable {R : Type} [CommRing R] [ERep R]
variable {P : PLRing.{0,0}} [ERep P.A] [ERep P.M]

def uData (L : ℕ∞) (f : (basic R).res.Hom P) : ETask :=
  enumRing R ∧ₑ plData P ∧ₑ getE L ∧ₑ
    getE (fun a : R => f.ring (basicRing R a))

abbrev uScal {T : Tray} (b : (basic R).Hom T) (x : R) : T := b.f x

variable {f : (basic R).res.Hom P}

/-- What it takes to evaluate a Church name from U. -/
def evalOps {T : Tray} [ERep T] [ERep T.log.M] (d : UData f T) : ETask :=
  trayOps T ∧ₑ getE (uScal d.base) ∧ₑ getE d.x ∧ₑ getE d.m

instance repU (L : ℕ∞) (f : (basic R).res.Hom P) :
    ERep ((basic R).U L f) where
  task x := ALL (T : Tray.{0}) [ERep T] [ERep T.log.M] (d : UData f T) (h : T.At L),
    evalOps d ⟶ₑ getE ((U.lift d h).f x)

instance repUlog (L : ℕ∞) (f : (basic R).res.Hom P) :
    ERep ((basic R).U L f).log.M where
  task x := ALL (T : Tray.{0}) [ERep T] [ERep T.log.M] (d : UData f T) (h : T.At L),
    evalOps d ⟶ₑ getE ((U.lift d h).map x)

def univData (L : ℕ∞) (f : (basic R).res.Hom P) : ETask :=
  trayFrameData ((basic R).U L f) ∧ₑ
    getE (uScal (U.base L f)) ∧ₑ getE (U.x L f)

end

namespace EffectiveU

/-- Underlying function of a morphism between discrete trays. -/
def basicHom {R S : Type} [CommRing R] [CommRing S]
    (b : (basic R).Hom (basic S)) : R → S :=
  fun a => b.f a

/-- A square acts effectively if the given arrows are effective on elements.
No need for any enumeration or equality tests for this. -/
theorem map :
    Can (ALL
        (R : Type) [CommRing R] [ERep R]
        (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
        (L : ℕ∞) (f : (basic R).res.Hom P)
        (R' : Type) [CommRing R'] [ERep R']
        (P' : PLRing.{0,0}) [ERep P'.A] [ERep P'.M]
        (L' : ℕ∞) (f' : (basic R').res.Hom P')
        (hle : L' ≤ L) (b : (basic R).Hom (basic R')) (p : P.Hom P')
        (h : p.comp f = f'.comp b.res),
      getE (basicHom b) ⟶ₑ getE ⇑p.ring ⟶ₑ getE ⇑p.map ⟶ₑ
      getE ⇑(U.map hle b p h).f) := by
  eff_intro' R P L f R' P' L' f' hle b p h (x,xalg)
  eff_intro' T d ha
  eff_change getE (((U.lift d ha).comp (U.map hle b p h)).f x)
  rw [U.lift_map]
  eff_apply xalg T (d.pull b p h) (ha.mono hle)
  eff_change trayOps T ∧ₑ
    getE (fun a : R => uScal d.base (basicHom b a)) ∧ₑ
    getE (fun a : P.A => d.x (p.ring a)) ∧ₑ
    getE (fun m : P.M => d.m (p.map m))
  eff

end EffectiveU

/-- Assembly node: effective universal tray. -/
class EffectiveU : Prop where
  univ : Can (ALL (R : Type) [CommRing R] [ERep R]
      (P : PLRing.{0,0}) [ERep P.A] [ERep P.M]
      (L : ℕ∞) (f : (basic R).res.Hom P),
    uData L f ⟶ₑ univData L f)

end OAI.NumberTheory.Transcendence.Effective
