module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ArcBuilder
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.AxisSections
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Formal covariance of product arcs

Uniformly in the vertical case (i=y) and the crossing case (i≠y).
Use page transfer, generating in the *source* by sections.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Atlas
variable {A : T.Atlas} [A.Valid]
    {w u : NNReal} {f : Profile T.K} {i : J}
open Ledger WireSys


theorem axis_kernel_tape (A : T.Atlas) [A.Valid] (i : J) (w : NNReal) (f) :
    T.axis i (A.isTape.kernel w f) = A.kernel i w.property f := by
  rw [A.kernel_axis]
  exact congrArg (T.axis i).app
    (T.D.sub.incl.injective (A.isTape.onWires.incl_kernel w f))

theorem axis_sections_tape (A : T.Atlas) [A.Valid] (i : J) (w : NNReal) (x : T.unary.pred X) :
    T.axis i (A.isTape.sections w x) = A.sections i w.property (T.axis i x) := by
  rw [A.sections_axis, ← T.enter_incl]
  exact congrArg (T.enter i) (A.isTape.onWires.incl_sections w x)

theorem axis_pair_sections (A : T.Atlas) [A.Valid] (y i : J) (w : NNReal)
    (x : T.unary.pred X) :
    T.axis i (A.isTape.sections w x) = A.sections y w.property (T.axis y x) := by
  rw [← axis_sections_tape]
  let p : Empty ↪ _root_.Unit := ⟨Empty.elim, fun {a} => a.elim⟩
  let g (j : J) : _root_.Unit ↪ J := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim ..⟩
  obtain ⟨r,hr⟩ := (T.reindex_iff p (T.axis () (A.isTape.sections w x))).mpr
    (fun | (), _ => by rw [axis_sections_tape]; exact A.sections_const () w.property (T.axis () x))
  have key (j : J) :
      T.axis j (A.isTape.sections w x) = T.reindex (p.trans (g j)) r := by
    rw [T.reindex_trans]
    change _ = T.reindex _ (T.reindex p r)
    rw [hr,T.reindex_axis]
    rfl
  rw [key,key y, show p.trans (g i) = p.trans (g y) by ext e; exact e.elim]

namespace JetArc

variable {j : Arc (T.prod J) A.tapeWire T.Z}

theorem via_unary (h : A.JetArc y i j) (hf : f.mass ≤ w) (x : T.unary.pred X) :
    T.axis i (A.isTape.jet w f x) = j.wCut w f (T.axis y x) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact Page.transfer (A.isTape.holds_page f) (h.book.holds f)
    (A.isTape.travels_page _ (show p ∈ A.tape.uses from by rw [A.uses]; trivial))
    (h.book.travels f p) rfl rfl (T.axis i) (T.axis y)
    (fun u => (axis_kernel_tape ..).trans (h.kernel u f).symm)
    (axis_pair_sections A y i) hf x

private theorem via {k : I} {l : I} {j' : Arc (T.prod I) A.tapeWire T.Z}
    (h : A.JetArc y i j) (h' : A.JetArc k l j')
    (e g : (T.prod J).Emb (T.prod I))
    {f' : Profile T.K} (m : f'.mass = f.mass)
    (kernel : ∀ w (hw : 0 ≤ w), e (A.kernel i hw f) = A.kernel l hw f')
    (sections : ∀ w (hw : 0 ≤ w) (x : (T.prod J).pred X),
      e (A.sections y hw x) = A.sections k hw (g x))
    (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    e (j.wCut w f x) = j'.wCut w f' (g x) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have holds := h'.book.holds f'
  have travels := h'.book.travels f' p
  rw [m] at holds travels
  exact Page.transfer (h.book.holds f) holds (h.book.travels f p) travels
    rfl rfl e g
    (fun u => by rw [h.book.kernel,h'.book.kernel]; exact kernel _ _)
    (fun u => sections _ _) hf x

theorem via_reindex {j' : Arc (T.prod I) A.tapeWire T.Z}
    (h : A.JetArc y i j) (g : J ↪ I) (h' : A.JetArc (g y) (g i) j')
    (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    T.reindex g (j.wCut w f x) = j'.wCut w f (T.reindex g x) :=
  via h h' (T.reindex g) (T.reindex g) rfl
    (fun _ _ => A.reindex_kernel ..)
    (fun _ _ _ => (A.sections_reindex ..).symm) hf x

theorem via_act (h : A.JetArc y i j) (hf : f.mass ≤ w)
    (x : (T.prod J).pred X) {v} (hv : v y = 1) :
    T.act v (j.wCut w f x) = j.wCut w (f.right (v i)) (T.act v x) :=
  via h h (T.act v) (T.act v) (f.mass_right _)
    (fun _ _ => A.act_kernel ..)
    (fun _ _ _ => (A.sections_act hv _ _).symm) hf x

theorem via_actAt (h : A.JetArc y y j) (hf : f.mass ≤ w)
    (x : (T.prod J).pred X) (z) :
    T.actAt y z (j.wCut w f x) = j.wCut w (f.right z) x :=
  via h h (T.actAt y z) (.id _) (f.mass_right _)
    (fun _ _ => A.actAt_kernel ..)
    (fun _ hw x => (T.mem_const.mp (A.sections_const y hw x)) z) hf x

end JetArc
end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
