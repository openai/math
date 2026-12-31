module

public import OAI.NumberTheory.Langlands.AF.Frame
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Maps under frames, tensor operations

See `AF.Frame`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} {E : Ac} {X Y Z W : C} {X' Y' Z' W' : D} {X'' Y'' : E}

theorem AF.atMor_eq_iff' (F : AF C D) (i : IsoA (F X) X') (j : IsoA (F Y) Y')
    {f : Mor X Y} {g : Mor X' Y'} :
    F.atMor i j f = g ↔ i.inv ≫ₐ F.map f = g ≫ₐ j.inv := by
  rw [atMor, ← Mor.seq_assoc, j.seq_hom_eq_iff]

private theorem invExt {a b : IsoA X Y} (h : a.inv = b.inv) : a = b :=
  congrArg IsoA.symm (show a.symm = b.symm from IsoA.ext h)

namespace STFun

variable [SemTensor C] [SemTensor D] [SemTensor E] (F : STFun C D) (G : STFun D E)
  (i : IsoA (F X) X') (j : IsoA (F Y) Y') (k : IsoA (F Z) Z') (l : IsoA (F W) W')

def mulFrame : IsoA (F (X ⊗ₒ Y)) (X' ⊗ₒ Y') :=
  (F.mul _ _).symm.trans (i.tensor j)

theorem mulFrame_inv : (F.mulFrame i j).inv = i.inv ⊗ₐ j.inv ≫ₐ (F.mul _ _).hom :=
  rfl

theorem mulFrame_hom : (F.mulFrame i j).hom = (F.mul _ _).inv ≫ₐ i.hom ⊗ₐ j.hom :=
  rfl

theorem atMor_tMap (f : Mor X Z) (g : Mor Y W) :
    F.atMor (F.mulFrame i j) (F.mulFrame k l) (f ⊗ₐ g) =
      F.atMor i k f ⊗ₐ F.atMor j l g := by
  rw [AF.atMor_eq_iff', mulFrame_inv, mulFrame_inv, Mor.seq_assoc, ← F.mul_nat,
    ← Mor.seq_assoc, ← Mor.seq_assoc _ _ (F.mul Z W).hom, tMap_seq_tMap, tMap_seq_tMap]
  simp [AF.atMor]

theorem atMor_tBraid :
    F.atMor (F.mulFrame i j) (F.mulFrame j i) (tBraid X Y).hom = (tBraid _ _).hom := by
  rw [AF.atMor_eq_iff', mulFrame_inv, mulFrame_inv, Mor.seq_assoc, F.braid, raₐ% tBraid_nat]

private theorem splitLeft {A B V D E : C} (f : Mor A B) (g : Mor B V) (h : Mor D E) :
    (f ≫ₐ g) ⊗ₐ h = f ⊗ₐ h ≫ₐ g ▷ₐ E := by
  rw [tMap_seq_tMap, Mor.seq_aid]

private theorem splitRight {A B V D E : C} (h : Mor D E) (f : Mor A B) (g : Mor B V) :
    h ⊗ₐ (f ≫ₐ g) = h ⊗ₐ f ≫ₐ E ◁ₐ g := by
  rw [tMap_seq_tMap, Mor.seq_aid]

theorem atMor_tAssoc :
    F.atMor (F.mulFrame (F.mulFrame i j) k) (F.mulFrame i (F.mulFrame j k))
      (tAssoc X Y Z).hom = (tAssoc _ _ _).hom := by
  rw [AF.atMor_eq_iff']
  simp only [mulFrame_inv]
  rw [splitLeft, splitRight]
  simp only [Mor.seq_assoc]
  rw [F.assoc, raₐ% tAssoc_nat]

theorem mulFrame_refl :
    F.mulFrame (.refl (F X)) (.refl (F Y)) = (F.mul X Y).symm := by
  apply IsoA.ext
  simp [mulFrame_hom]

theorem mulFrame_trans (a : IsoA X' Z') (b : IsoA Y' W') :
    (F.mulFrame i j).trans (a.tensor b) = F.mulFrame (i.trans a) (j.trans b) := by
  apply IsoA.ext
  simp [mulFrame, tMap_seq_tMap]

theorem seqFrame_mulFrame (a : IsoA (G X') X'') (b : IsoA (G Y') Y'') :
    F.seqFrame G.toAF (F.mulFrame i j) (G.mulFrame a b) =
      (F.seq G).mulFrame (F.seqFrame G.toAF i a) (F.seqFrame G.toAF j b) := by
  apply invExt
  simp only [AF.seqFrame, IsoA.trans_inv, AF.iso, mulFrame_inv, seq_mul, IsoA.trans_hom,
    AF.map_seq, Mor.seq_assoc]
  rw [← raₐ% G.mul_nat, tMap_seq, Mor.seq_assoc]

theorem mulFrame_sti {F' : STFun C D} (e : STI F' F) :
    (e.app _).trans (F.mulFrame i j) =
      F'.mulFrame ((e.app X).trans i) ((e.app Y).trans j) := by
  apply IsoA.ext
  simp only [IsoA.trans_hom, mulFrame_hom, tMap_seq]
  rw [← (F'.mul X Y).hom_seq_eq_iff]
  rw [raₐ% e.mul]
  simp

end STFun

namespace TFun

variable [Tensor C] [Tensor D] [Tensor E] (F : TFun C D) (G : TFun D E)
  (i : IsoA (F X) X')

theorem atMor_tLUnit :
    F.atMor (F.mulFrame F.unit.symm i) i (tLUnit X).hom = (tLUnit _).hom := by
  rw [AF.atMor_eq_iff', STFun.mulFrame_inv, IsoA.symm_inv]
  have h : F.unit.hom ⊗ₐ i.inv = tUnit D ◁ₐ i.inv ≫ₐ F.unit.hom ▷ₐ F X := by
    rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  rw [h, Mor.seq_assoc, Mor.seq_assoc, F.lunit, tLUnit_nat]

theorem atMor_tRUnit :
    F.atMor (F.mulFrame i F.unit.symm) i (tRUnit X).hom = (tRUnit _).hom := by
  rw [AF.atMor_eq_iff', STFun.mulFrame_inv, IsoA.symm_inv]
  have h : i.inv ⊗ₐ F.unit.hom = i.inv ▷ₐ tUnit D ≫ₐ F X ◁ₐ F.unit.hom := by
    rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  rw [h, Mor.seq_assoc, Mor.seq_assoc, F.runit, tRUnit_nat]

theorem seqFrame_unit :
    F.seqFrame G.toAF F.unit.symm G.unit.symm = (F.seq G).unit.symm := by
  rfl

theorem unit_ti {F' : TFun C D} (e : TI F' F) :
    (e.app _).trans F.unit.symm = F'.unit.symm := by
  apply IsoA.ext
  simp only [IsoA.trans_hom, IsoA.symm_hom]
  have := Mor.post e.unit F.unit.inv
  rwa [Mor.seq_assoc, IsoA.hom_inv, IsoA.hom_seq_eq_iff, Mor.seq_aid] at this

end TFun
end OAI.NumberTheory.Langlands

/-!
## Compatible frames in a square of tensor functors

Definition and lemmas for passing to product frames. This ensures that
operations (tensor and sum) are available also for diagrams built of such
squares with chosen compatible frames.
-/

namespace OAI.NumberTheory.Langlands.TI

open scoped Ac

variable {A : Ac} {B : Ac} {C : Ac} {D : Ac}
  [Tensor A] [Tensor B] [Tensor C] [Tensor D]
  {F : TFun A B} {G : TFun B D} {H : TFun A C} {K : TFun C D}
  {W W' : A} {X X' : B} {Y Y' : C} {Z Z' : D}

/-- Compatibility of frames with the comparison isomorphism of a square. -/
def Frames (q : TI (F.seq G) (H.seq K))
    (i : IsoA (F W) X) (j : IsoA (G X) Z)
    (a : IsoA (H W) Y) (b : IsoA (K Y) Z) : Prop :=
  F.seqFrame G.toAF i j = (q.app W).trans (H.seqFrame K.toAF a b)

variable {q : TI (F.seq G) (H.seq K)}
  {i : IsoA (F W) X} {j : IsoA (G X) Z} {a : IsoA (H W) Y} {b : IsoA (K Y) Z}
  {i' : IsoA (F W') X'} {j' : IsoA (G X') Z'} {a' : IsoA (H W') Y'} {b' : IsoA (K Y') Z'}
  (h : q.Frames i j a b) (h' : q.Frames i' j' a' b')

include h h'

theorem Frames.atMor (f : Mor W W') :
    G.atMor j j' (F.atMor i i' f) = K.atMor b b' (H.atMor a a' f) := by
  rw [← AF.seq_atMor, ← AF.seq_atMor, h, h']
  exact (H.seq K).atMor_ai _ _ q.toAI f

theorem Frames.bip :
    q.Frames (F.bipFrame i i') (G.bipFrame j j') (H.bipFrame a a') (K.bipFrame b b') := by
  rw [Frames, AF.seqFrame_bipFrame, AF.seqFrame_bipFrame, h, h']
  exact ((H.seq K).bipFrame_ai _ _ q.toAI).symm

theorem Frames.tensor :
    q.Frames (F.mulFrame i i') (G.mulFrame j j') (H.mulFrame a a') (K.mulFrame b b') := by
  rw [Frames, STFun.seqFrame_mulFrame, STFun.seqFrame_mulFrame, h, h']
  exact ((H.seq K).mulFrame_sti _ _ q.toSTI).symm

omit h h' in
theorem frames_unit (q : TI (F.seq G) (H.seq K)) :
    q.Frames F.unit.symm G.unit.symm H.unit.symm K.unit.symm :=
  ((H.seq K).unit_ti q).symm

omit h h' in
/-- Pre-whiskering with left reassociation. -/
def prePair {E : Ac} [Tensor E] (J : TFun E A) (q : TI (F.seq G) (H.seq K)) :
    TI ((J.seq F).seq G) ((J.seq H).seq K) where
  toAI := (q.pre J).toAI
  mul x y := by
    simpa only [TFun.seq_toSTFun, STFun.seq_mul, IsoA.trans_hom, AF.iso_hom,
      AF.map_seq, Mor.seq_assoc] using! (q.pre J).mul x y
  unit := by
    simpa only [TFun.seq_unit, IsoA.trans_hom, AF.iso_hom, AF.map_seq, Mor.seq_assoc]
      using! (q.pre J).unit

end OAI.NumberTheory.Langlands.TI
