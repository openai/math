module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketAppend
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Generic
public import OAI.NumberTheory.Transcendence.Deep.Vertical.BTWindow
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketRoot

/-!
# The exact quotient recorded by a stamp, at Gauss
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open Deep MeasureET Curves L Arith.Local

variable {T F U : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    [Fintype U] [DecidableEq U] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes} {l : ℕ} [NeZero l]

structure Seed (R : TraceRep C ρ) (p : Nat.Primes) where
  xs : RootsOf p R.base.x
  η : Cyclo p qbar

namespace Seed

variable (u : Seed R p) {y z : TracePt C.line}

abbrev x (g : R.Arrow y) := R.roots g u.xs

def e (g : R.Arrow y) : Cyclo p y.Ω := u.η.map (R.inc g)

def w (g : Event R p) : N.Pair p := .make (u.x g) (u.e g)

lemma x_change (f : y.Hom z) (g : R.Arrow y) :
    u.x (R.changePt f g) = (u.x g).map f.f f.map_x := R.roots_change ..

lemma e_change (f : y.Hom z) (g : R.Arrow y) :
    u.e (R.changePt f g) = (u.e g).map f.f := Cyclo.ext fun _ => R.inc_change ..

lemma near_pre (g : Event R p) (s t : R.Γ) (j : ℕ) :
    (u.w (R.pre g s)).Near (u.w (R.pre g t)) j ↔
      R.rootAct (p.val^j) s = R.rootAct (p.val^j) t := by
  have hz := u.η.primitive_of_ne (NeZero.ne _) j
  change (R.roots (R.pre g s) u.xs).z j = (R.roots (R.pre g t) u.xs).z j ∧
      R.inc (R.pre g s) (u.η.z j) = R.inc (R.pre g t) (u.η.z j) ↔ _
  rw [R.roots_pre,R.roots_pre,Subtype.val_inj,(R.root g _).injective.eq_iff,
    R.inc_pre,R.inc_pre, (R.inc g).injective.eq_iff]
  refine ⟨fun ⟨h₁,h₂⟩ => R.rootAct_ext p C.pos.ne' _ h₁ ?_,
    fun h => ⟨by rw [h], R.gal_eq_of_rootAct C.pos.ne' h hz.pow_eq_one⟩⟩
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rwa [← cycQ_spec p _ hz.pow_eq_one, ← cycQ_spec p _ hz.pow_eq_one]

end Seed

namespace Event

def turn (g : Event R p) (τ : PX.localGal p) : Event R p :=
  R.changePt (TracePt.gaussEnd _ τ.val.toAlgHom) g

end Event

lemma Seed.w_turn (u : Seed R p) (g : Event R p) (τ : PX.localGal p) :
    u.w (Event.turn g τ) = (u.w g).turn τ := by
  rw [w,Event.turn,x_change,e_change]
  rfl

namespace Stamp

variable {m j : ℕ} {A A₀ : Cover C.line}
    (S : Stamp R p m j A) (S₀ : Stamp R p m 0 A₀)

def sheet (g : Event R p) : PX.H p A →ₐ[PX.K p] PX.C p :=
  (PX.fiberEquiv p A).symm (S.route g)

lemma sheet_fiber (g : Event R p) : PX.fiberEquiv p A (S.sheet g) = S.route g :=
  Equiv.apply_symm_apply ..

lemma sheet_ι (g : Event R p) (a : A) : S.sheet g (PX.ι p A a) = (S.route g).val a := by
  rw [← S.sheet_fiber, PX.fiberEquiv_apply]

lemma sheet_onto : Function.Surjective S.sheet :=
  (PX.fiberEquiv p A).symm.surjective.comp S.onto

lemma sheet_turn (g : Event R p) (τ : PX.localGal p) :
    S.sheet (Event.turn g τ) = τ.val.toAlgHom.comp (S.sheet g) := by
  apply (PX.fiberEquiv p A).injective
  rw [S.sheet_fiber]
  apply Subtype.ext
  ext a
  rw [PX.fiberEquiv_apply,AlgHom.comp_apply,S.sheet_ι]
  exact S.changePt _ _ _
lemma sheet_pre (u : Seed R p) (g : Event R p) (s t) :
    S.sheet (R.pre g s) = S.sheet (R.pre g t) ↔
      R.rhoMod (p.val^m) s = R.rhoMod (p.val^m) t ∧
      (u.w (R.pre g s)).Near (u.w (R.pre g t)) j := by
  rw [sheet,sheet,(PX.fiberEquiv p A).symm.injective.eq_iff,S.eq,u.near_pre,Prod.ext_iff]
  rfl

lemma sheet_joint (u : Seed R p) (g g' : Event R p) :
    S.sheet g = S.sheet g' ↔ S₀.sheet g = S₀.sheet g' ∧ (u.w g).Near (u.w g') j := by
  obtain ⟨g₀⟩ := R.nonempty (.gauss _ p)
  obtain ⟨_,rfl⟩ := (R.bijective_pre g₀).surjective g
  obtain ⟨_,rfl⟩ := (R.bijective_pre g₀).surjective g'
  rw [S.sheet_pre u,S₀.sheet_pre u,and_iff_left (N.Pair.near_zero ..)]

include S in
lemma size_pow {J} (hj : j = J*m) :
    A.deg ≤ (p.val ^ (rate T F + 2*J)) ^ m := by
  rw [← pow_mul,add_mul,mul_assoc,← hj]
  exact S.size

end Stamp

end OAI.NumberTheory.Transcendence.MumfordTate.B
