module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Pass
public import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Relay
public import OAI.NumberTheory.Langlands.Port.PortSys
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! Representing an entropy geometry in a register system. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Lab EN

variable {R : Arith} (T : LMS R.B) (r : Regs finiteKit.groupoid R)

/-- A display of thermal and related states in the local metric system. -/
structure Poster (G : Geo finiteKit) where
  showAt {A : Alphabet} : State G A → T (r.row A)
  iso (A) : Isometry (showAt (A := A))
  zero (A) : showAt (A := A) 0 = 0
  gate {A B} (g : Gate A B) (x) : showAt (push g x) = T.act (r.iso g) (showAt x)
  pair {A B} (x : State G A) (y : State G B) :
    showAt (x ⊗ₑ y) = T.act (r.mulIso A B) (T.mul (showAt x) (showAt y))

variable (X : Row R.B) {A B : Alphabet}

/-- Include a new marker register on the right. -/
def fold (r : Regs finiteKit.groupoid R) (X : Row R.B) (A B : Alphabet) :
    (X * r.row A * r.row B).Iso (X * r.row (A.prod B)) :=
  (Row.Iso.mulAssoc ..).trans ((Row.Iso.refl X).mul (r.mulIso A B))

def sleeve (g : Gate A B) :
    (X * r.row A).Iso (X * r.row B) :=
  (Row.Iso.refl X).mul (r.iso g)

def tandem (x : T (X * r.row A)) (y : T (r.row B)) :
    T (X * r.row (A.prod B)) :=
  T.act (fold r X A B) (T.mul x y)

namespace Poster

variable {T r} {G : Geo finiteKit} (P : Poster T r G)

def post (x : State G A) : T (X * r.row A) := T.mul 0 (P.showAt x)

theorem post_zero : P.post X (A := A) 0 = 0 := by
  rw [post, P.zero, T.mul_zero_zero]

theorem post_gate (g : Gate A B) (x : State G A) :
    P.post X (push g x) = T.act (sleeve r X g) (P.post X x) := by
  rw [post, P.gate, sleeve, post, T.act_mul, T.act_zero]

theorem post_pair (x : State G A) (y : State G B) :
    P.post X (x ⊗ₑ y) = tandem T r X (P.post X x) (P.showAt y) := by
  rw [post, P.pair, tandem, post, fold, T.act_trans,
    T.act_mulAssoc, T.act_mul, T.act_zero]

end Poster
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Routing signal states through passive ports. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open EN Lab

variable {R : Arith} [LMS.CompletionTheory.{0}]
  {v : R.Place} (r : Regs finiteKit.groupoid R)
  {A B D : Alphabet}

def route (f : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : v.system (r.row A)) : v.system (r.row B) :=
  (f.bind r.bus).sys v x

theorem route_trans (f : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (g : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port B D) (x : v.system (r.row A)) :
    route r (f.trans g) x = route r g (route r f x) := by
  unfold route
  rw [Port.bind_trans]
  exact Port.sys_trans (B := r.row B) _ _ _ _

theorem route_gate (g : Gate A B) (x : v.system (r.row A)) :
    route r g.port x = v.system.act (r.iso g) x := by
  rw [route, Port.bind_gate]
  exact Port.sys_ofIso _ _ _

theorem route_left (B : Alphabet) (x : v.system (r.row A)) :
    route r (.left A B) x = v.system.act (r.mulIso A B) (v.system.mul x 0) := by
  rw [route, Port.bind_left]
  exact Port.sys_mk _ _ _

namespace Poster

variable {r} {Γ : Geo finiteKit} (P : Poster v.system r Γ)

theorem show_left (B : Alphabet) (x : State Γ A) :
    P.showAt (x ⊗ₑ (0 : State Γ B)) = route r (.left _ _) (P.showAt x) := by
  rw [P.pair, P.zero, route_left]

variable {G I : Type} [Finite I]

theorem show_companion (d : Recipe G I) (i : I) (g : G)
    (q : State Γ d.Hot)
    (emit : Emit (tip d i) (A := d.Hot) ⟨far d i g, trivial⟩ q 0) :
    route r (companion d i g) (P.showAt q) = route r d.hot (P.showAt q) := by
  let e : Gate (d.Hot.prod (d.Phase i)) (d.Hot.prod (d.Phase i)) :=
    feedGate _ _ (far d i g)
  have inv : push e.symm (q ⊗ₑ 0) = q ⊗ₑ 0 :=
    push_injective e ((push_push_symm _ _).trans emit.symm)
  change route r ((Port.left d.Hot _).trans (e.symm.port.trans _)) _ = _
  rw [← relay_left d i, route_trans, route_trans, route_trans,
    route_gate, ← P.show_left, ← P.gate, inv]

end Poster
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
