module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Annual
public import OAI.NumberTheory.Langlands.DG.Stem.Faint

/-!
# A family of shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

abbrev Family (A B : I → Heart) := ∀ i, Shot (A i) (B i)

def flare {a b : Heart} (s : Shot a b) (X : (Db a.C).Obj) :=
  (price _).cost (atV (opMap s.g) X)

private lemma flareOf {a b : Heart} (s : Shot a b) :
    ∃ F : (Db a.C).Obj ⥤ (Db b.C).Obj,
      TriCat.Exact (C := (Db a.C).triCat) (D := (Db b.C).triCat) F ∧
      ∀ X, flare s X = (price _).mass (F.obj X) := by
  obtain ⟨F,g,h⟩ := (Db a.C ⇉ Db b.C).triCat.cone (opMap s.g)
  refine ⟨F.h,DGCat.Obj.exact F,fun X => ?_⟩
  exact (price _).cost_eq ((vert (K := (Db a.C).bar) (Db b.C) X).exact h)

variable {T : Type} (m : Filter T) (s : T → Family A B)

def Soft : (yard U A).Obj → Prop :=
  Faint U.f m (fun t i => flare (s t i))

set_option backward.isDefEq.respectTransparency.types false in
lemma soft_stable : (yard U A).triCat.Stable (Soft m s) := by
  refine Dims.susp_stable (.of_forall fun t => .of_forall fun i => ?_)
    (.of_forall fun t => .of_forall fun i => ?_)
  · obtain ⟨F,h,k⟩ := flareOf (s t i)
    exact ⟨fun z => le_of_eq ((k _).trans ((price _).mass_of_isZero (h.isZero z))),
      fun g => by simpa only [k] using (price _).mass_triangle (g.map h)⟩
  · obtain ⟨F,h,k⟩ := flareOf (s t i)
    intro X Y g
    rw [k,k, Price.mass_susp _ (g.map h)]

abbrev src (s : Family A B) : Test A B := fun i => (s i).src
abbrev dst (s : Family A B) : Test A B := fun i => (s i).dst

def Funds (U : UFrame I) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in m, Paid U (src (s t)) ∧ Budget U (dst (s t)) M

variable (U)

def Wet (X : Entries A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in m, ∀ᶠ i in U.f, bill ((s t i).g.app (X i)) ≤ ε

variable {U m s}

lemma Wet.soft (f : Funds m s U) {X} (h : Wet U m s X) :
    Soft m s (skiff U X) := by
  obtain ⟨M,_,b⟩ := f
  intro ε e
  filter_upwards [b,h _ e] with t p v
  filter_upwards [p.1.exact,p.2,v] with i a b c
  exact (op_cost a b.1 (s t i).g (X i)).le.trans c

variable (B)

def Chill (tips : Entries A → Prop) (X : (yard U A).Obj) : Prop :=
  ∀ (T : Type) (m : Filter T) (s : T → Family A B), Funds m s U →
    (∀ Y, tips Y → Wet U m s Y) → Soft m s X

lemma chill_tip {tips : Entries A → Prop} {X} (x : tips X) :
    Chill B tips (skiff U X) :=
  fun _ _ _ f h => Wet.soft f (h _ x)

lemma chill_stable (tips : Entries A → Prop) : (yard U A).triCat.Stable (Chill B tips) := by
  unfold Chill
  refine TriCat.stable_forall (fun T => TriCat.stable_forall (fun m =>
    TriCat.stable_forall (fun s => TriCat.stable_forall (fun _ =>
      TriCat.stable_forall (fun _ => soft_stable m s)))))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
