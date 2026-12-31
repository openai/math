module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Device
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Pane
import all OAI.NumberTheory.Langlands.ED.Framed.Constant

/-!
# Frame action as a constant pencil in the wire realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED Scope
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {H K X Y : C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {B : Type} [CommRing B] [Algebra k B]
  (L : S.sys.Loader S.sys H) (M : S.sys.Loader S.sys K)

def music (S : Scope C) (k₀ : Scalars C k) : Target S.D where
  scalar a := tScalar (S.F.mapUnit (k₀ (algebraMap K0 k a)))
  short := ShortExactA

lemma eff (S : Scope C) (k₀ : Scalars C k) : (music S k₀).Effective where
  scalar_add _ _ _ := by simp [music]
  scalar_mul a b Z := by
    simp only [music]
    rw [mul_comm, map_mul, map_mul]
    exact (congrArg (fun u => tScalar u Z) (S.F.mapUnit_seq ..)).trans (tScalar_seq ..)
  scalar_one Z := by
    simp only [music, map_one]
    exact (congrArg (fun u => tScalar u Z) S.F.mapUnit_aid).trans (tScalar_aid ..)
  natural a _ _ f := tScalar_nat ..
  realization := ⟨{
    cat := S.D
    j := AF.id _
    bijective := fun _ _ => Function.bijective_id
    short_iff := fun _ _ => Iff.rfl
    retract := fun {_ Z} _ _ _ => ⟨Z, ⟨IsoA.refl Z⟩⟩
    ext_or_ker := .inl (fun {_ _ Z} _ _ _ => ⟨Z, ⟨IsoA.refl Z⟩⟩) }⟩

namespace Key
variable (q : Key k₀ B S X)

def load : Key k₀ B S (H ⊗ₒ X) where
  op := (L.functor.endHom (S.i X)).comp q.op
  scal a := by
    change L.arr (q.op _) = _
    rw [q.scal, L.arr_map, tScalar_tensor_right]

variable [Division] {d : Type} [Fintype d] (p : Framed k d B)

def play : Diagram d S.D where
  obj _ := S.F X
  map f := S.val (q.op (p.eval f))

lemma pencil [Division.Laws] {D} (hd : ED.IsDomain D) :
    IsPencil (music S k₀) D (q.play p) := by
  refine p.isPencil_constant (((look S).endHom _).comp q.op) (eff ..) ?_ hd
  intro a
  change S.val (q.op _) = _
  rw [q.scal]
  exact S.F.map_tScalar ..

end Key
end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
