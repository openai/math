module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Stack
public import OAI.NumberTheory.Langlands.LatticeModifications.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.TotalFlare

/-! # Comparing arrows via a placement -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Place
open Filter
open scoped Ac

variable [Serre.Available.{0}] {I J : Type} {U : UFrame I} {V : UFrame J}
    {A : I → Heart} {b : U.Branch V} {B : J → Heart} {F : Flash A b B}
    (p : F.Batch)
    {X Y : ∀ i, (A i).C} {X' Y' : ∀ j, (B j).C}
    (x : F.Place X X') (y : F.Place Y Y')

def Lit (g g' : ∀ j, Mor (X' j) (Y' j)) : Prop :=
  ∀ᶠ i in U.f, ∃ f f' : x.Midd y i,
    (p i).rel ((x.row i).clasp.dawn (y.row i).clasp f)
      ((x.row i).clasp.dawn (y.row i).clasp f') ∧
    (∀ᶠ j in (b.over i).f, f j ≍ g j) ∧
    ∀ᶠ j in (b.over i).f, f' j ≍ g' j

variable {p} (s : Clear U A)
    (hx : (Heart.plan U A).ok X) (hy : (Heart.plan U A).ok Y)

local notation "P" => Heart.plan U A
local notation "N" => Heart.plan U (fun i => Heart.step (b.over i) B)
local notation "Q" => Heart.plan V B

def traceBlade (g : ∀ j, Mor (X' j) (Y' j)) :=
  (x.total hx).hom ≫ₐ (right b B).map ((Q).totalMap X' Y' g) ≫ₐ (y.total hy).inv

private theorem chase (g : ∀ j, Mor (X' j) (Y' j)) (w : ∀ i, x.Midd y i)
    (hw : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, w i j ≍ g j) :
    x.traceBlade y hx hy g =
      F.left.map ((P).totalIso X hx).hom ≫ₐ
      F.fire (X := (P).obj X hx) (Y := (P).obj Y hy)
        (fun i => (x.row i).clasp.dawn (y.row i).clasp (w i)) ≫ₐ
      F.left.map ((P).totalIso Y hy).inv := by
  have a : (right b B).map ((Q).totalMap X' Y' g) =
      ((right b B).iso ((Q).totalIso X' (x.ok' hx))).hom ≫ₐ
      x.rmap y hx hy g ≫ₐ
      ((right b B).iso ((Q).totalIso Y' (y.ok' hy))).inv := by
    rw [ULPlan.totalMap,dite_eq_left (And.intro (x.ok' hx) (y.ok' hy)),AF.map_seq,AF.map_seq]
    rfl
  have k : F.fire (X := (P).obj X hx) (Y := (P).obj Y hy)
        (fun i => (x.row i).clasp.dawn (y.row i).clasp (w i)) =
      ((fl b B).iso (x.up hx)).hom ≫ₐ
      (fl b B).map (x.via y hx hy w) ≫ₐ
      ((fl b B).iso (y.up hy)).inv := by
    show _ = (fl b B).map _ ≫ₐ _ ≫ₐ (fl b B).map _
    rw [← AF.map_seq, ← AF.map_seq]
    unfold fire
    congr 1
    unfold up via
    rw [ULPlan.iso, ULPlan.iso]
    dsimp only
    rw [← ULPlan.map_seq, ← ULPlan.map_seq]
    rfl
  rw [traceBlade, a, via_fl x y hx hy w g hw, k]
  simp only [total, iso, IsoA.trans, IsoA.symm, Mor.seq_assoc,
    raₐ% IsoA.inv_hom, raₐ% IsoA.hom_inv]
  rfl

theorem Lit.pair {g g' : ∀ j, Mor (X' j) (Y' j)}
    (h : Lit p x y g g') :
    (F.stack s p).rel (x.traceBlade y hx hy g) (x.traceBlade y hx hy g') := by
  have h' : ∀ᶠ i in U.f, ∃ w : x.Midd y i × x.Midd y i,
      (p i).rel ((x.row i).clasp.dawn (y.row i).clasp w.1)
        ((x.row i).clasp.dawn (y.row i).clasp w.2) ∧
      (∀ᶠ j in (b.over i).f, w.1 j ≍ g j) ∧
      ∀ᶠ j in (b.over i).f, w.2 j ≍ g' j :=
    h.mono fun i ⟨f,f',k⟩ => ⟨(f,f'),k⟩
  obtain ⟨w,r⟩ := U.eventually_exists.mp h'
  rw [chase x y hx hy g (fun i => (w i).1) (r.mono fun _ k => k.2.1),
    chase x y hx hy g' (fun i => (w i).2) (r.mono fun _ k => k.2.2)]
  refine (F.stack s p).seq ((F.stack s p).map _) ((F.stack s p).seq ?_ ((F.stack s p).map _))
  exact ⟨_,_, r.mono (fun _ k => k.1),rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Place
