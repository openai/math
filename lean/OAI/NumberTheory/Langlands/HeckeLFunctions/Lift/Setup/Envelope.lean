module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Star
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Germs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Pair

/-!
# Envelope and saturation condition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


section
omit [U.Good] [AddCommGroup P] [Module ℝ P] [Lattice P]

/-- b=true adds the reduced requirement. -/
structure Clipped (b : Bool) (X : D.Test) (x : (U.dec X).DSeq) : Prop where
  ok : (U.dec X).DOk x
  star : b = true → (U.dec X).dsym x ∈ U.family.star.on X

namespace Clipped

variable {U} {b : Bool} {X Y : D.Test} {x y : (U.dec X).DSeq}

lemma zero : U.Clipped b X 0 := ⟨.zero, fun _ => by
  simp⟩

lemma mono (h : U.Clipped b X x) (hy : |y| ≤ |x|) :
    U.Clipped b X y :=
  ⟨h.ok.mono hy, fun b => U.family.saturated_star.solid h.ok (h.star b) hy⟩

lemma le (h : U.Clipped b X x) (ny : 0 ≤ y) (hy : y ≤ x) :
    U.Clipped b X y :=
  h.mono (by rwa [abs_of_nonneg ny, abs_of_nonneg (ny.trans hy)])

lemma add (h : U.Clipped b X x) (j : U.Clipped b X y) : U.Clipped b X (x+y) :=
  ⟨h.ok.add j.ok, fun b => by
    rw [Deco.dsym_add h.ok j.ok]
    exact (U.family.star.on X).add_mem (h.star b) (j.star b)⟩

lemma neg (h : U.Clipped b X x) : U.Clipped b X (-x) := h.mono (abs_neg _).le

lemma basic (h : U.Clipped b X x) : U.Clipped false X x := ⟨h.ok, by simp⟩

lemma pull (h : U.Clipped b X x) (f : Y ⟶ X) :
    U.Clipped b Y ((U.family.hom f).dSeq x) :=
  ⟨h.ok.map _, fun b => by
    rw [← (U.family.hom f).dmap_dsym h.ok]
    exact U.family.star.res f (h.star b)⟩

lemma map {D' : Display k} [IsSite D] [IsSite D'] {P' : Type}
    {V : Setup D' P'} {F : DisplayMap D' D} {X : D'.Test}
    {x} (h : U.Clipped b (F.obj X) x) (m : U.family.Mapping V.family F) :
    V.Clipped b X ((m X).dSeq x) :=
  ⟨h.ok.map _, fun b => by
    rw [← (m X).dmap_dsym h.ok]
    exact m.star (h.star b)⟩

end Clipped
end

variable (s : U.ord.S) (X : D.Test)

/-- m(1,f). -/
def nib (x : U.WireSeq X s) : (U.dec X).DSeq :=
  fun i => Trop.pair k (U.toMer s X (x i))

def PaidNib (b : Bool) (s X) (x : U.WireSeq X s) : Prop :=
  U.Clipped b X (U.nib s X x)

lemma nib_nonneg (x) : 0 ≤ U.nib s X x := fun _ => Trop.pair_nonneg ..


namespace PaidNib

variable {U s X} {x y : U.WireSeq X s} {b : Bool}

lemma scalar (z : ℕ → k) :
    U.PaidNib b s X (fun i => algebraMap _ _ (z i)) := by
  have : U.nib s X (fun i => algebraMap _ _ (z i)) = 0 := by
    funext i
    rw [nib, Pi.zero_apply, show U.toMer s X _ = _ from (U.toMer s X).hom.commutes (z i),
      Trop.pair_algebraMap]
  rw [PaidNib,this]
  exact .zero

lemma add (h : U.PaidNib b s X x) (j : U.PaidNib b s X y) :
    U.PaidNib b s X (x+y) :=
  (Clipped.add h j).le (nib_nonneg _ _ _ _) fun i => by
    simp only [nib,Pi.add_apply]
    rw [show U.toMer s X _ = _ from map_add (U.toMer s X).hom (x i) (y i)]
    exact Trop.pair_add_le ..

lemma neg (h : U.PaidNib b s X x) : U.PaidNib b s X (-x) :=
  Clipped.le h (nib_nonneg _ _ _ _) fun i => by
    simp only [nib,Pi.neg_apply]
    rw [show U.toMer s X _ = _ from map_neg (U.toMer s X).hom (x i), Trop.pair_neg]

lemma mul (h : U.PaidNib b s X x) (j : U.PaidNib b s X y) :
    U.PaidNib b s X (x*y) :=
  (Clipped.add h j).le (nib_nonneg _ _ _ _) fun i => by
    simp only [nib,Pi.add_apply,Pi.mul_apply]
    rw [show U.toMer s X _ = _ from map_mul (U.toMer s X).hom (x i) (y i)]
    exact Trop.pair_mul_le ..


lemma either (h : U.PaidNib b s X x) (j : U.PaidNib b s X y)
    {z} (hz : ∀ i, z i = x i ∨ z i = y i) : U.PaidNib b s X z :=
  (Clipped.add h j).le (nib_nonneg _ _ _ _) fun i => by
    simp only [nib,Pi.add_apply]
    rcases hz i with e|e
    · rw [e]; exact le_add_of_nonneg_right (Trop.pair_nonneg ..)
    · rw [e]; exact le_add_of_nonneg_left (Trop.pair_nonneg ..)

lemma basic (h : U.PaidNib b s X x) : U.PaidNib false s X x :=
  Clipped.basic h

lemma res (h : U.PaidNib b s X x) {t} (a : s ≤ t) :
    U.PaidNib b t X (thread (U.ord.res a X) x) := by
  have e : U.nib t X (thread (U.ord.res a X) x) = U.nib s X x := by
    funext i
    simp only [nib, thread_apply]
    rw [← ConcreteCategory.comp_apply, U.res_toMer]
  rwa [PaidNib,e]

lemma pull (h : U.PaidNib b s X x) {Y} (f : Y ⟶ X) :
    U.PaidNib b s Y (thread (U.ord.pull s f) x) := by
  have e : U.nib s Y (thread (U.ord.pull s f) x) =
      (U.family.hom f).dSeq (U.nib s X x) := by
    funext i
    simp only [nib, thread_apply]
    rw [Deco.Hom.dSeq_apply, ← ConcreteCategory.comp_apply, U.pull_toMer, nib, Trop.map_pair]
    rfl
  rw [PaidNib,e]
  exact Clipped.pull h f


lemma transport
    {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
    [IsSite D] [IsSite D'] {V : Setup D' P'} [V.Good]
    {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {t : V.ord.S} {Y : D'.Test}
    {x : U.WireSeq (F.obj Y) s} (h : U.PaidNib b s _ x)
    (a : U.Compare V F φ) (g : U.ord.Transports V.ord F φ s t) :
    V.PaidNib b t Y (thread (g.map Y) x) := by
  have e : V.nib t Y (thread (g.map Y) x) =
      (a.mapping Y).dSeq (U.nib s _ x) := by
    funext i
    simp only [nib, thread_apply]
    rw [Deco.Hom.dSeq_apply, ← ConcreteCategory.comp_apply,
      U.transport_toMer V a g, nib, Trop.map_pair]
    rfl
  rw [PaidNib,e]
  exact Clipped.map h a.mapping

end PaidNib
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
