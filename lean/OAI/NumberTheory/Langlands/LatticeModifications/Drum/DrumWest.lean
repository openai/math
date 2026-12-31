module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.PoseRectangle

/-!
# Splitting a tape to the left factor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}

open Lab
open scoped Ac

variable {K : LabelKit} {d : Drum S I} {A B D : Badges}

/-- Restrict tape to a new word containing the drum slot.
No condition for empty tape. -/
def west (A : Badges) : (t : d.Tape D) → (t ≠ [] → d.slot ∈ A.slots) → d.Tape A
  | [], _ => []
  | n::t, h => ⟨n, h (by simp)⟩ :: west A t (fun _ => h (by simp))

lemma west_length (t : d.Tape D) (h) : (west A t h).length = t.length := by
  induction t with
  | nil => rfl
  | cons n t ih => simp [west, ih]

def pileGate {X Y Z : Lab K} (E : Lab K) (g : Gate (X.prod Y) Z) :
    (t : d.Tape D) → (h : t ≠ [] → d.slot ∈ A.slots) →
    Gate ((E.pile X (west A t h).length).prod Y) (E.pile Z t.length)
  | [], _ => g
  | _::t, h => (Gate.assoc ..).trans ((Gate.refl E).prod (pileGate E g t (fun _ => h (by simp))))

lemma act_pile {X Y Z E : Lab K} {M : Lab K → Type*} (G : Weaver M)
    (g : Gate (X.prod Y) Z) (x : M X) (y : M Y)
    (u : d.Note A → M E) (v : d.Note D → M E)
    (e : ∀ a b, a.1 = b.1 → u a = v b)
    (t : d.Tape D) (h) :
    G.act (pileGate E g t h) (G.mul (G.heap x u (west A t h)) y) =
      G.heap (G.act g (G.mul x y)) v t := by
  induction t with
  | nil => rfl
  | cons n t ih =>
    have ht := h (by simp)
    refine (G.act_trans (.assoc ..)
      ((Gate.refl E).prod (pileGate E g t (fun _ => ht)))
      (G.mul (G.mul (u ⟨n, ht⟩) (G.heap x u (west A t (fun _ => ht)))) y)).trans ?_
    rw [G.act_assoc, G.act_prod, G.act_refl, ih, e _ n rfl]
    rfl

variable [GenericKit.{0}] [VelocityKit.{0}] {R : RateAtlas K}
  (r : Station I l y)

def gateWest (R : RateAtlas K) (P : Reserve)
    (h : CatWords A B D) (t : d.Tape D) (hw) (i : I) :
    Gate ((d.lab r R P A (west A t hw) i).prod (r.lab R P B i)) (d.lab r R P D t i) :=
  pileGate _ (stack.merge _ (r.cat_word h i)) t hw

section point

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  (q : Vocalist R p C) (P : Reserve)
  (h : CatWords A B D) (t : d.Tape D) (hw : t ≠ [] → d.slot ∈ A.slots)

def mergeWest (i : I) :=
  (q.rep.tensIso _ _).trans (q.rep.gate (gateWest r R P h t hw i))

lemma cut_mergeWest {i} {x : r.poses A i} {y : r.poses B i} {z : r.poses D i}
    (hx : z.Projects x) (hy : z.Projects y) :
    ((gen C).iso (mergeWest r q P h t hw i)).sub
      ((d.cut r q.vox P A (west A t hw) i x).tensor (r.cut q.vox P B i y)) =
      d.cut r q.vox P D t i z := by
  let g := stack.merge (S.chassis.brocade R r.x (r.lens i).layer P) (r.cat_word h i)
  have base : q.vox.weave.act g (q.vox.weave.mul (r.cut q.vox P A i x)
      (r.cut q.vox P B i y)) = r.cut q.vox P D i z := by
    rw [r.cut_projects _ _ hx, r.cut_projects _ _ hy]
    exact q.vox.panelCut_merge _ _ _ _ _ _
  refine (q.rep.genericPair (gateWest ..) _ _).trans ?_
  refine (act_pile q.vox.weave g _ _ _
    (fun n => d.pin r q.vox i (z.pair ⟨_, n.2⟩) n) ?_ t hw).trans ?_
  · rintro ⟨b,hb⟩ ⟨c,hc⟩ rfl
    rw [← hx.pair]
  · rw [base]
    rfl

end point

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  (q : ∀ i, Vocalist R p (C i)) (g : Gears) (P : Reserve)
  (h : CatWords A B D) (t : d.Tape D) (hw : t ≠ [] → d.slot ∈ A.slots)

local notation "western" => d.capsule r (fun i => Vocalist.vox (q i)) g P A (west A t hw)
local notation "eastern" => r.capsule (fun i => Vocalist.vox (q i)) g P B
local notation "whole" => d.capsule r (fun i => Vocalist.vox (q i)) g P D t

include h in
lemma mass_west (i) :
    (whole).mass i = (western).mass i * (eastern).mass i := by
  simp only [capsule, stretch_eq, west_length]
  rw [r.capsuleMass g P h, mul_assoc]

variable (dis : Disjoint A.slots B.slots)

include h dis

lemma unit_west (i) :
    (whole).unit i = (western).unit i * (eastern).unit i := by
  simp only [capsule, stretch_eq, west_length, Station.capsule]
  rw [h.reserve_unit _ _ _ _ _ dis, mul_assoc]

def capsuleWest : Aerial.Pairing (western).aerial (eastern).aerial (whole).aerial where
  iso i := mergeWest r (q i) P h t hw i
  unit := unit_west r q g P h t hw dis

end OAI.NumberTheory.Langlands.LatticeModifications.Drum
