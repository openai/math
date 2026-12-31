module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.System.Chords
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Total

/-!
# Labels on chart arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record
open CategoryTheory Sites Chart

variable {k : Type} [CommRing k] {κ : Cardinal.{0}}

namespace Chord

variable {X : Chart κ (Aff k)} {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (c : Chord X G)

theorem trans_trivial (h : ∀ m x, c.val m x = 1)
    {a b : X.model.Test} (u : a ⟶ b) (x) : c.law.trans u x = 1 := by
  rw [law_trans, inv_eq_one]
  apply hom_induction (fun _ _ v => ∀ x, c.run v x = 1) _ _ _ a b u x
  · intros; rw [run_gen, h]
  · intro S a b m h' x
    have e := c.run_comp (inv (vgen m h')) (vgen m h') x
    rw [IsIso.inv_hom_id, run_id] at e
    rw [show ∀ x, c.run (vgen m h') x = 1 from fun x => (c.run_gen ..).trans (h ..), one_mul] at e
    exact e.symm
  · intro _ _ _ _ _ h₁ h₂ x
    rw [run_comp, h₂, h₁, one_mul]

theorem trans_toChart (a : X.model.Test) (x) :
    c.law.trans (toChart a) x = 1 := by
  rw [law_trans, toChart, run_gen, c.unit, inv_one]

set_option backward.isDefEq.respectTransparency.types false in
theorem trans_step (m : X.Move) (x) :
    c.law.trans (X.step m) x = (c.val m x)⁻¹ := by
  rw [law_trans, step, run_gen, show pt X.universal = 𝟙 _ from rfl, spaceMap_id, ContinuousMap.id_apply]

end Chord

namespace System

variable {C : Type} [SmallCategory C] (S : System κ (Aff k) C)
  (T : Transport k κ) {i j : C}
abbrev core (i : C) : (S.pseudo T).total.Test :=
  ((S.pseudo T).incl i).obj (S.chart i).universal

def host (f : i ⟶ j) (p : (S.map f).Plan) :
    Choice (S.map f) (S.chart i).universal :=
  ⟨p, _, Category.id_comp _⟩

def door (f : i ⟶ j) (p : (S.map f).Plan) :
    S.core T i ⟶ S.core T j :=
  Pseudo.arr f ((T.one _).cmp ((T.one _).place _) (S.host f p) ≫ toChart _)

theorem base_door (f : i ⟶ j) (p : (S.map f).Plan) :
    baseMap (S.door T f p) = (S.map f).run p := by
  erw [door, Pseudo.arr_base, baseMap_comp, TransportOne.base_cmp,
    base_toChart, Category.id_comp]
  rfl

variable {S} {N : C → Type} [∀ i, Group (N i)] [∀ i, TopologicalSpace (N i)]
  [∀ i, IsTopologicalGroup (N i)] {M : Groups N}

namespace Chords

variable (c : S.Chords M)
variable {X Y : (S.pseudo T).total.Test}

/-- Label in transport direction. -/
def total (a : X ⟶ Y) : C(X.base.space, N Y.data.idx) :=
  ((c.gauge T a.idx).val X.data.fiber)⁻¹ * (c.chord _).law.trans a.val

theorem total_arr (f u) (x) :
    c.total T (Pseudo.arr f u : X ⟶ Y) x =
      ((c.gauge T f).val X.data.fiber x)⁻¹ * (c.chord _).law.trans u x := rfl
theorem total_door (f : i ⟶ j) (p : (S.map f).Plan) (x) :
    c.total T (S.door T f p) x = (c.val f p x)⁻¹ := by
  have h : (c.map f).here (S.host f p) x = c.val f p x := by
    change c.val f p (spaceMap (𝟙 _) x) = _
    rw [spaceMap_id, ContinuousMap.id_apply]
  erw [door, total_arr, c.resolve T f (S.host f p), h, TransLaw.trans_comp, Chord.trans_toChart,
    mul_one, mul_inv_rev, inv_mul_cancel_right]

theorem total_const (a : X ⟶ Y) (x)
    (h : ∀ p y, c.val (𝟙 Y.data.idx) p y = 1)
    (g : N Y.data.idx) (e : ∀ p y, c.val a.idx p y = g) :
    c.total T a x = g⁻¹ := by
  have h' : ∀ m y, (c.chord _).val m y = 1 := fun m y => h _ _
  have b : (c.gauge T a.idx).val X.data.fiber x = g := e _ _
  exact (c.total_arr T (X := X) (Y := Y) a.idx a.val x).trans
    (by rw [Chord.trans_trivial _ h', b, mul_one])

end Chords
end System
end OAI.NumberTheory.Langlands.FundamentalCurve.Record
