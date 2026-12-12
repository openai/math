module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Gen
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-!
# Transport with readers: pullback and image of tensor-closed classes

For a reader `r : Gen K I → J`, a system `U : RSys L J n` can give rise
to a system `X : RSys K I n` by reading the generators. We say that
X reads U (via r). The reader needn't work on all systems U (it gives all
operators for X but still the existence of a period matrix with the
prescribed jumps is a nontrivial condition). It does automatically work on
all of a tensor-generated class as soon as it works on generators.

* `Pred.Reading`: pull back a class of X's to a class of U's.
* `Pred.Readable`: image of a class of U's, closed under subquotients.
-/

@[expose] public section
noncomputable section

open Function Matrix

namespace OAI.NumberTheory.Transcendence.Groups.RSys

variable {K L : IntermediateField ℚ ℂ} {I J : Type*} {r : Gen K I → J}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {U : RSys L J n} {V : RSys L J m}
  {X : RSys K I n} {Y : RSys K I m}

namespace Reads

variable {f : Matrix m n ℂ}

lemma of_mono (h : Reads r V Y) (hf : U.IsHom V f) (hf' : X.IsHom Y f)
    (hi : Injective f.mulVec) : Reads r U X where
  read i := Units.ext (mat_cancel_left hi (by rw [hf.comm, hf'.gen_comm, h.read]))

lemma of_epi (h : Reads r U X) (hf : U.IsHom V f) (hf' : X.IsHom Y f)
    (hs : Surjective f.mulVec) : Reads r V Y where
  read i := Units.ext (mat_cancel_right hs (by rw [← hf.comm, ← hf'.gen_comm, h.read]))

lemma mono (h : Reads r V Y) (hf : U.IsHom V f)
    (hi : Injective f.mulVec) : ∃ X, Reads r U X ∧ X.IsHom Y f := by
  obtain ⟨X,hf'⟩ := (hf.range.of_reads h).exists_domain hf.rat hi
  exact ⟨X, h.of_mono hf hf' hi, hf'⟩

lemma epi (h : Reads r U X) (hf : U.IsHom V f)
    (hs : Surjective f.mulVec) : ∃ Y, Reads r V Y ∧ X.IsHom Y f := by
  obtain ⟨Y,hf'⟩ := (hf.ker.of_reads h).exists_codomain hf.rat hs
  exact ⟨Y, h.of_epi hf hf' hs, hf'⟩

lemma subquotient (h : Reads r V Y) (huv : U.Subquotient V) :
    ∃ X, Reads r U X ∧ X.Subquotient Y := by
  obtain ⟨n,W,i,p,hi,hi',hp,hp'⟩ := huv
  obtain ⟨Z,hZ,hZi⟩ := h.mono hi hi'
  obtain ⟨X,hX,hXp⟩ := hZ.epi hp hp'
  exact ⟨X,hX,n,Z,i,p,hZi,hi',hXp,hp'⟩

end Reads

namespace Pred

variable {p : Pred K I} {q : Pred L J}

variable (r p) in
/-- Systems read by some system satisfying p. -/
def Reading : Pred L J :=
  fun _ _ _ U => ∃ X, Reads r U X ∧ p X

variable (L r) in
lemma TensorClosed.reading (hp : p.TensorClosed) : (p.Reading (L := L) r).TensorClosed where
  unit := ⟨_, .unit, hp.unit⟩
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨_,hX,hpX⟩ ⟨_,hY,hpY⟩
    exact ⟨_, hX.sum hY, hp.sum hpX hpY⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨_,hX,hpX⟩ ⟨_,hY,hpY⟩
    exact ⟨_, hX.tens hY, hp.tens hpX hpY⟩
  dual := by
    rintro _ _ _ _ ⟨_,hX,hpX⟩
    exact ⟨_, hX.dual, hp.dual hpX⟩
  subquotient := by
    rintro _ _ _ _ _ _ _ _ ⟨_,hY,hpY⟩ huv
    obtain ⟨X,hX,h⟩ := hY.subquotient huv
    exact ⟨X, hX, hp.subquotient hpY h⟩

variable (r q) in
/-- Subquotients of systems reading systems satisfying q. -/
def Readable : Pred K I :=
  fun _ _ _ X => ∃ (m : FI) (V : RSys L J m) (Y : RSys K I m),
    Reads r V Y ∧ q V ∧ X.Subquotient Y

lemma readable_of_reads (hX : Reads r U X) (hU : q U) :
    q.Readable r X := ⟨.of n, U, X, hX, hU, .refl X⟩

lemma Readable.subquotient (h : q.Readable r Y) (hxy : X.Subquotient Y) :
    q.Readable r X := by
  obtain ⟨m,V,Z,hZ,hV,h⟩ := h
  exact ⟨m,V,Z,hZ,hV,hxy.trans h⟩

variable (r) in
lemma TensorClosed.readable (hq : q.TensorClosed) : (q.Readable r).TensorClosed where
  unit := readable_of_reads .unit hq.unit
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨m,_,_,hX,hU,h⟩ ⟨n,_,_,hY,hV,k⟩
    exact ⟨.of (Sum m n), _, _, hX.sum hY, hq.sum hU hV, h.sum k⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨m,_,_,hX,hU,h⟩ ⟨n,_,_,hY,hV,k⟩
    exact ⟨.of (m × n), _, _, hX.tens hY, hq.tens hU hV, h.tens k⟩
  dual := by
    rintro _ _ _ _ ⟨m,_,_,hX,hU,h⟩
    exact ⟨m, _, _, hX.dual, hq.dual hU, h.dual⟩
  subquotient := by intro _ _ _ _ _ _ _ _; exact Readable.subquotient

lemma TensorClosed.of_reading (hp : p.TensorClosed) (hU : p.Reading r U)
    (hX : Reads r U X) : p X := by
  obtain ⟨Y,hY,hpY⟩ := hU
  exact hp.subquotient hpY ((Subquotient.refl U).of_reads hX hY)

lemma TensorClosed.readable_le (hp : p.TensorClosed) (h : q ≤ p.Reading r) :
    q.Readable r ≤ p := by
  rintro _ _ _ _ ⟨m,V,Z,hZ,hV,hs⟩
  exact hp.subquotient (hp.of_reading (h _ _ _ _ hV) hZ) hs

end Pred

lemma IsPolarization.of_reads
    {i : I} {t : RSys K I Unit} {s : RSys L J Unit} {B}
    (h : U.IsPolarization (r (.inl i)) s B)
    (hX : Reads r U X) (ht : Reads r s t) : X.IsPolarization i t B where
  isHom := h.isHom.of_reads hX (hX.dual.lineTwist ht)
  posDef := by rw [← hX.inl]; exact h.posDef

lemma Polarizable.of_reads
    {i : I} {t : RSys K I Unit} {s : RSys L J Unit}
    (h : U.Polarizable (r (.inl i)) s)
    (hX : Reads r U X) (ht : Reads r s t) : X.Polarizable i t := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, hB.of_reads hX ht⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
