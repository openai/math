module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Strap
public import OAI.NumberTheory.Langlands.AG.API

/-!
# An inspection with chosen frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open _root_.CategoryTheory AG Space Wall QC
open Link
variable {R : Roster} {S : Shape R} {A : R.Alg}

abbrev Pins (S : Shape R) := Σ j, S.Seat j
def teeth {y : S.sailSpace A} (e : Harness y) : Pins S → A :=
  fun p => e.vec p.1 p.2

variable {X : Space R.k} (s : X ⟶ S.sailSpace)

structure Rig where
  space : Space R.k
  over : space ⟶ X
  charted : Charted space
  frames {A : R.Alg} (x : space A) : Harness (s.app (over.app x))
  teeth_map {A B : R.Alg} (φ : A ⟶ B) (x : space A) (p : Pins S) :
    φ (teeth (frames x) p) = teeth (frames (space.map φ x)) p
  lifts {A : R.Alg} [PerfectRing A R.p] (x : X A) (e : Harness (s.app x)) :
    ∃ z, over.app z = x ∧ teeth (frames z) = teeth e

namespace Rig

abbrev raw (X : Space R.k) (S : Shape R) := X ×ₛ R.meadow (Pins S)

def slots (j : S.Panel) :=
  panelSlot j (prod.fst (Y := R.meadow (Pins S)) ≫ s)

def pin (j : S.Panel) : (slots s j).line.sheaf.Sec :=
  Sec.map ((QC.pull (prod.fst ≫ s)).map (S.sailQ j))
    { eval := fun x i => core.proj R.p _ (x.2 ⟨j,i⟩)
      naturality := by
        intro A B x y φ h
        subst y
        funext i
        exact ConcreteCategory.congr_hom (core.map_proj R.p φ).symm _ }

def here : Set (raw X S).Pt := ⋂ j, (pin s j).nonvanishing
def chart := (raw X S).onSet (here s)

lemma inside (x : raw X S A) :
    (chart s).mem x ↔ ∀ j, (slots s j).line.IsFrame ((pin s j).eval x) := by
  change (∀ p, point x p ∈ here s) ↔ _
  simp only [here, Set.mem_iInter]
  exact forall_comm.trans (forall_congr' fun j => (pin s j).away_mem_line x)

def pinFrame (x : (chart s).space A) (j) : (slots s j).Frame x.val :=
  ((inside s _).mp x.property j).frame

lemma pf_vec (x : (chart s).space A) (j) :
    (pinFrame s x j).vec = (pin s j).eval x.val :=
  Line.IsFrame.vec_frame _

def harness (x : (chart s).space A) : Harness (s.app x.val.1) :=
  ⟨fun j => ⟨(pinFrame s x j).coeffL⟩⟩

lemma harness_map {B : R.Alg} (φ : A ⟶ B) (x : (chart s).space A) (p : Pins S) :
    φ (teeth (harness s x) p) = teeth (harness s ((chart s).space.map φ x)) p := by
  let y := (chart s).space.map φ x
  have e : (pinFrame s x p.1).map φ (show _ = y.val from rfl) = pinFrame s y p.1 := by
    apply Line.Frame.ext
    rw [Line.Frame.vec_map, pf_vec, pf_vec]
    exact (pin s _).naturality φ _
  have h := (pinFrame s x p.1).coeff_eval_map ((slots s p.1).t p.2) φ (show _ = y.val from rfl)
  rw [e] at h
  exact h.symm

def make [ChartedAPI R.k] (hx : Charted X) (hm : Charted (R.meadow (Pins S))) : Rig s where
  space := (chart s).space
  over := (chart s).ι ≫ prod.fst
  charted := by
    have op : IsOpen (here s) := isOpen_iInter_of_finite fun j =>
      (pin s j).isOpen_nonvanishing (slots s j).line.isLine.isBundle
    exact (hx.prod hm).openImm (openImm_onSet op)
  frames := harness s
  teeth_map := harness_map s
  lifts {B} _ x e := by
    choose u hu using fun j => S.surjective_sailQ j (s.app x) (e.e j).vec
    let y : raw X S B := (x, fun p => inv (core.proj R.p B) (u p.1 p.2))
    let d (j) : (slots s j).line.Frame y := ⟨(e.e j).coeffL⟩
    have hd (j) : (d j).vec = (pin s j).eval y := by
      change (e.e j).vec = (S.sailQ j).app (s.app x) _
      rw [← hu]
      refine congrArg _ (funext fun i => ?_)
      exact (ConcreteCategory.congr_hom (IsIso.inv_hom_id (core.proj R.p B)) (u j i)).symm
    let z : (chart s).space B := ⟨y, (inside s _).mpr fun j => ⟨_, hd j⟩⟩
    have dz (j) : pinFrame s z j = d j := Line.Frame.ext _ _ ((pf_vec s z j).trans (hd j).symm)
    exact ⟨z, rfl, funext fun p =>
      congrArg (fun b => (slots s p.1).row y b p.2) (dz p.1)⟩

end Rig

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
