module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
public import OAI.NumberTheory.Langlands.EN.EntropyPull
import OAI.NumberTheory.Langlands.CLaws

/-! # Restricting a voice along labels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

lemma SGFun.seq_assoc_mul {G H I J : SG} (r : SGFun G H) (s : SGFun H I) (t : SGFun I J)
    (A B : G) :
    ((r.seq s).seq t).mul A B = (r.seq (s.seq t)).mul A B := by
  simp [map_seq]

namespace LatticeModifications.Vocal

open CategoryTheory.Langlands

open EN

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {K L : LabelKit} {G : Geo K}

omit [LocalCore C] [SemTensor C] [TailTensor C] in
open CForm in
private lemma comp {P Q R : FG C} (e : IsoA P Q) (g : IsoA Q R) (x : CForm P) :
    reframe (e.trans g) x = reframe g (reframe e x) :=
  (reframe_eq _).mpr ⟨(integral_reframe ..).seq (integral_reframe ..),
    (integral_reframe_inv ..).seq (integral_reframe_inv ..)⟩

section
variable {r : KitRep K (FB C)}

def pullPlain (V : Vocal r G) (f : KitFun L K) : Vocal (f.sg.seq r) (G.pull f) where
  draw x := V.draw (repeated x)

lemma Good.pullPlain {V : Vocal r G} (h : V.Good) (f : KitFun L K) :
    (V.pullPlain f).Good where
  length A := h.length (f A)
  cold A := h.cold (f A)
  isometry A := h.isometry (f A)
  disp x y := h.disp (repeated x) (repeated y)
  gate e x := h.gate (f.gate e) (repeated x)
  tens {A B} x y := by
    have e : (KitRep.fiber (f.sg.seq r)).tensIso A B =
        (r.fiber.tensIso (f A) (f B)).trans (r.fiber.gate (f.mul A B)) :=
      f.sg.seq_assoc_mul r (genT C).core A B
    rw [e]
    rw [comp]
    exact (h.gate (f.mul A B) (repeated x ⊗ₑ repeated y)).trans
      (congrArg _ (h.tens _ _))

end

variable {I : SG} {r : SGFun K.groupoid I} {F : SGFun I (FB C).core}

/-- Same voice with multiplication reassociated. -/
def pullSeq (V : Vocal (r.seq F) G) (f : KitFun L K) :
    Vocal ((f.sg.seq r).seq F) (G.pull f) where
  draw x := V.draw (repeated x)

lemma Good.pullSeq {V : Vocal (r.seq F) G} (h : V.Good) (f : KitFun L K) :
    (V.pullSeq f).Good where
  length A := h.length (f A)
  cold A := h.cold (f A)
  isometry A := h.isometry (f A)
  disp x y := h.disp (repeated x) (repeated y)
  gate e x := h.gate (f.gate e) (repeated x)
  tens {A B} x y := by
    have e : (KitRep.fiber ((f.sg.seq r).seq F)).tensIso A B =
        (KitRep.fiber (f.sg.seq (r.seq F))).tensIso A B := by
      rw [KitRep.fiber_tensIso, KitRep.fiber_tensIso]
      exact congrArg _ (f.sg.seq_assoc_mul r F A B)
    rw [e]
    exact (h.pullPlain f).tens x y

end LatticeModifications.Vocal
end OAI.NumberTheory.Langlands
