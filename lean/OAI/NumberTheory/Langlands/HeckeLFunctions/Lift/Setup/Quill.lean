module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Pages
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Envelope
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Ragged
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leafing

/-!
# Regular sequences

Paper 3 §25, cart:rings. The regular rings are specified as
subsheaves of pages; b=false for S, b=true for S_*.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


/-- Conditions on a representative. -/
structure Quill (b : Bool) (s X) (x : U.WireSeq X s) : Prop where
  order : U.Ragged s X 0 x
  height : U.PaidNib b s X x

/-- Admission before localization. -/
def Stroked (b : Bool) (X : D.Test) (x : U.N X) : Prop :=
  ∃ s y, U.Quill b s X y ∧ U.reel X s y = x

/-- Regularity. -/
def Letter (b : Bool) (X : D.Test) (x : U.N X) : Prop :=
  Locally X (fun Y f => U.Stroked b Y (U.np f x))

variable {U} {b : Bool} {X Y : D.Test} {s t : U.ord.S}
variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
    {V : Setup D' P'} [V.Good]
    {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {t' : V.ord.S} {X' : D'.Test}

namespace Quill

variable {x y : U.WireSeq X s}

lemma res (h : U.Quill b s X x) (a : s ≤ t) :
    U.Quill b t X (thread (U.ord.res a X) x) :=
  ⟨h.order.res a, h.height.res a⟩

lemma pull (h : U.Quill b s X x) (f : Y ⟶ X) :
    U.Quill b s Y (thread (U.ord.pull s f) x) :=
  ⟨h.order.pull f, h.height.pull f⟩


lemma transport [IsSite D] [IsSite D']
    {x : U.WireSeq (F.obj X') s} (h : U.Quill b s _ x)
    (a : U.Compare V F φ) (g : U.ord.Transports V.ord F φ s t') :
    V.Quill b t' X' (thread (g.map X') x) :=
  ⟨by simpa only [map_zero] using h.order.transport a g, h.height.transport a g⟩

lemma basic (h : U.Quill b s X x) : U.Quill false s X x :=
  ⟨h.order, h.height.basic⟩

lemma scalar (z : ℕ → k) :
    U.Quill b s X (fun i => algebraMap _ _ (z i)) :=
  ⟨.tight (fun i => by
    rw [← (U.ord.inc s X).hom.commutes]
    exact .inc _), .scalar z⟩

lemma zero : U.Quill b s X 0 := by
  simpa [← Pi.zero_def] using scalar (U:=U) (s:=s) (X:=X) (b:=b) (fun _ => 0)

lemma one : U.Quill b s X 1 := by
  simpa [← Pi.one_def] using scalar (U:=U) (s:=s) (X:=X) (b:=b) (fun _ => 1)

lemma neg (h : U.Quill b s X x) : U.Quill b s X (-x) :=
  ⟨h.order.neg, h.height.neg⟩

lemma stroked (h : U.Quill b s X x) : U.Stroked b X (U.reel X s x) :=
  ⟨_,_,h,rfl⟩

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma add (h : U.Quill b s X x) (j : U.Quill b s X y) : U.Quill b s X (x+y) :=
  ⟨h.order.add j.order, h.height.add j.height⟩

lemma mul (h : U.Quill b s X x) (j : U.Quill b s X y) : U.Quill b s X (x*y) :=
  ⟨by simpa using h.order.mul j.order, h.height.mul j.height⟩

lemma either (h : U.Quill b s X x) (j : U.Quill b s X y)
    {z} (hz : ∀ i, z i = x i ∨ z i = y i) : U.Quill b s X z :=
  ⟨h.order.either j.order hz, h.height.either j.height hz⟩

end Quill

variable {x y : U.N X}

namespace Stroked

lemma pull (h : U.Stroked b X x) (f : Y ⟶ X) : U.Stroked b Y (U.np f x) := by
  obtain ⟨_,_,q,rfl⟩ := h
  rw [np_reel]
  exact (q.pull f).stroked

lemma map [IsSite D] [IsSite D']
    {x} (h : U.Stroked b (F.obj X') x) (a : U.Compare V F φ) :
    V.Stroked b X' (a.ncmp X' x) := by
  obtain ⟨s,_,q,rfl⟩ := h
  obtain ⟨_,g⟩ := a.ord.transports s
  rw [a.ncmp_reel_map g]
  exact (q.transport a g).stroked

lemma basic (h : U.Stroked b X x) : U.Stroked false X x :=
  let ⟨_,_,q,e⟩ := h
  ⟨_,_,q.basic,e⟩


lemma zero : U.Stroked b X 0 := ⟨⊥,0,.zero,map_zero _⟩

lemma one : U.Stroked b X 1 := ⟨⊥,1,.one,map_one _⟩

lemma neg (h : U.Stroked b X x) : U.Stroked b X (-x) := by
  obtain ⟨_,_,q,rfl⟩ := h
  rw [← map_neg]
  exact q.neg.stroked

lemma pair (h : U.Stroked b X x) (j : U.Stroked b X y) :
    ∃ s a c, U.Quill b s X a ∧ U.Quill b s X c ∧ U.reel X s a = x ∧ U.reel X s c = y := by
  obtain ⟨_,_,q,rfl⟩ := h
  obtain ⟨_,_,r,rfl⟩ := j
  exact ⟨_,_,_,q.res le_sup_left,r.res le_sup_right,reel_res _ _,reel_res _ _⟩

lemma letter (h : U.Stroked b X x) : U.Letter b X x :=
  Locally.all (fun _ => h.pull)

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma add (h : U.Stroked b X x) (j : U.Stroked b X y) : U.Stroked b X (x+y) := by
  obtain ⟨_,_,_,q,r,rfl,rfl⟩ := pair h j
  rw [← map_add]
  exact (q.add r).stroked

lemma mul (h : U.Stroked b X x) (j : U.Stroked b X y) : U.Stroked b X (x*y) := by
  obtain ⟨_,_,_,q,r,rfl,rfl⟩ := pair h j
  rw [← map_mul]
  exact (q.mul r).stroked

end Stroked


namespace Letter

lemma pull (h : U.Letter b X x) (f : Y ⟶ X) : U.Letter b Y (U.np f x) :=
  (Locally.pull h f).mono fun _ _ j => by rwa [np_comp]

lemma descend (h : Locally X (fun Y f => U.Letter b Y (U.np f x))) : U.Letter b X x :=
  h.bind fun _ _ j => Locally.mono j fun _ _ a => by rwa [← np_comp]

lemma map [IsSite D] [IsSite D']
    {x} (h : U.Letter b (F.obj X') x) (a : U.Compare V F φ) :
    V.Letter b X' (a.ncmp X' x) :=
  (Locally.comap F h).mono fun _ _ j => by rw [← a.ncmp_natural]; exact j.map a

lemma basic (h : U.Letter b X x) : U.Letter false X x :=
  Locally.mono h fun _ _ => Stroked.basic

lemma zero : U.Letter b X 0 := Stroked.zero.letter
lemma one : U.Letter b X 1 := Stroked.one.letter

lemma scalar (z : ℕ → k) :
    U.Letter b X (U.reel X s (fun i => algebraMap _ _ (z i))) :=
  (Quill.scalar z).stroked.letter

lemma neg (h : U.Letter b X x) : U.Letter b X (-x) :=
  Locally.mono h fun _ _ j => by rw [map_neg]; exact j.neg

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma add (h : U.Letter b X x) (j : U.Letter b X y) : U.Letter b X (x+y) :=
  (Locally.and h j).mono fun _ _ a => by rw [map_add]; exact a.1.add a.2


lemma mul (h : U.Letter b X x) (j : U.Letter b X y) : U.Letter b X (x*y) :=
  (Locally.and h j).mono fun _ _ a => by rw [map_mul]; exact a.1.mul a.2

end Letter
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
