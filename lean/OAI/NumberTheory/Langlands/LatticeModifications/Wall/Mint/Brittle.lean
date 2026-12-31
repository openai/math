module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Dulling
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Detection
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Road.Spot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Yard
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.GD.FreshHull

/-!
# A brittleness criterion

An interpolated WK value is actually zero on the reduction of two closed pieces
covering the node. This suffices to use it just like zero when pricing.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open AG Space Filter
variable {k : Type} [Field k] {X Y Z : Node k}
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] (j : ℕ)

def Breaks (x : X.K) (z : X.gd.Pixel) :=
  ∀ᶠ s in atTop, ∀ ⦃Y : Node k⦄ (u : Map Y X), Reduced Y.space →
    (∀ y, ptMap u.f y ∈ z.set) → u.kPull (sift p j (X := X) s x) = 0

def Brittle (x : X.K) :=
  ∃ z z', z ⊔ z' = ⊤ ∧ Breaks p j x z ∧ Breaks p j x z'

variable {p j}

lemma Breaks.pull {x : X.K} {z} (b : Breaks p j x z) (u : Map Y X) :
    Breaks p j (u.kPull x) (z.pull u.map) := by
  refine b.mono fun s h Y v a g => ?_
  rw [← Map.kPull_sift,← Map.kPull_trans]
  exact h _ a fun y => by rw [Map.trans,ptMap_comp]; exact g y

lemma Brittle.pull {x : X.K} (b : Brittle p j x) (u : Map Y X) :
    Brittle p j (u.kPull x) :=
  let ⟨_,_,e,h,g⟩ := b
  ⟨_,_,by rw [← GD.Pixel.sup_pull,e]; rfl,h.pull u,g.pull u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion Filter Node

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City S σ T} [C.Flourishes] [Finite σ] {i : C.Site}
  [C.Detects] [GD.FloorAPI R.k]

lemma Site.snap {x : i.view.K} {n} (h : Brittle R.p n x) {P} (z : i.Q.Pixel)
    (g : ∀ w, w ≤ z →
      (i.spot w).Match (i.Q.value w) n ((i.near w).kPull x) P) :
    Fades i z.set P := by
  have aux (t) (b : Breaks R.p n x t) : Fades i (z ⊓ t).set P := by
    let w := z ⊓ t
    obtain ⟨s,k⟩ := b.exists
    apply Detects.detect
    rw [← k (i.near w) w.reduced (fun y => (w.mem y).2),Map.kPull_sift]
    exact (g w inf_le_left).sifted R.p _
  obtain ⟨a,b,e,l,r⟩ := h
  have j : z = (z ⊓ a) ⊔ (z ⊓ b) := by rw [← inf_sup_left,e,inf_top_eq]
  rw [j]
  exact (aux _ l).union (aux _ r)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open _root_.CategoryTheory AG Space Filter Rive
variable {k : Type} [Field k] {X Y Z : Node k}

lemma Map.enter {j : Map Y X} (c : ClosedImm j.f) (f : j.map.FF) (s : j.Strict)
    (r : Reduced Z.space) (u : Map Z X)
    (h : Set.range (ptMap u.f) ⊆ Set.range (ptMap j.f)) :
    ∃ v : Map Z Y, (v.trans j).Agrees u ∧ (u.Strict → v.Strict) := by
  obtain ⟨p,e⟩ := c.exists_lift r u.f h
  obtain ⟨L,E⟩ := f.exists_lift u.map p e
  have t : ptMap p ⁻¹' Y.cap = ptMap u.f ⁻¹' X.cap := by
    rw [← s,← e]
    ext z
    simp
  exact ⟨⟨p,L,t.subset.trans u.sub⟩, ⟨.ofEq e E⟩, fun g => t.trans g⟩

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
  {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [EAPI k] [WK.StackAPI k] [ChargeAPI k]

variable {A : Type} [Preorder A] {T : Tower k A} {a b c : A}

def StepIce (P : T.Limb) (f : a ≤ b) :=
  EO.Calibrates (P.tower.step f).map (P.tower.strict f)

lemma StepIce.cracks {P : T.Limb} {f : a ≤ b} {g : b ≤ c}
    (fr : Sifting k p) (l : StepIce P f) (r : StepIce P g)
    {j : ℕ} {x : (T.obj a).K} (e : EO.part j (EO.charge x) = 0)
    (z : (T.obj c).gd.Pixel) (w : Set.range (ptMap (P.inc c).f) = z.set) :
    Breaks p j ((T.step g).kPull ((T.step f).kPull x)) z := by
  have d : EO.part j (EO.charge ((P.inc a).kPull x)) = 0 := by
    rw [← Map.pull_charge,← Map.pull_part,e,map_zero]
  refine (fr.kills l r d).mono fun s h Y u m n => ?_
  obtain ⟨v,k,-⟩ := Map.enter (P.closed c) (P.ff c) (P.strict c) m u
    (by rintro _ ⟨y,rfl⟩; exact w.symm.subset (n y))
  rw [← k.kPull_eq,← Map.kPull_sift,← Map.kPull_sift,Map.kPull_trans]
  rw [← Map.kPull_trans (P.inc c),(P.square _).kPull_eq,Map.kPull_trans,
    ← Map.kPull_trans (P.inc b),(P.square _).kPull_eq,Map.kPull_trans,
    Map.kPull_sift p (u := P.inc _),h,map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion Filter Node Rive

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City S σ T} [C.Flourishes]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

def Frost {i j : C.Site} (f : C.Road i j) :=
  ∀ {n : ℕ} {x : i.X.K}, EO.part n (EO.charge x) = 0 →
    Brittle R.p n (f.eye.kPull (i.w.gaze.kPull x))

private lemma rise (i : C.Site) {P Q : T.Limb} (p : P.tower.Warm) (q : Q.tower.Warm) :
    ∃ j, ∃ f : C.Road i j, StepIce P f.le ∧ StepIce Q f.le :=
  let ⟨_,⟨f⟩,⟨_,r⟩,_,s⟩ := i.high ((p i.age).and (q i.age))
  ⟨_,f,r,s⟩

omit [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] in
lemma Road.through {i j : C.Site} (f : C.Road i j) (x) :
    f.eye.kPull (i.w.gaze.kPull x) = j.w.gaze.kPull (f.step.kPull x) := by
  rw [← Map.kPull_trans,f.square.kPull_eq,Map.kPull_trans]

variable [BMLaws (Space R.k)] [CycleAPI R.k] [GradeLaw (Space R.k)]
  [HomogeneousSeeds (Space R.k)] [EAPI R.k] [WK.StackAPI R.k] [ChargeAPI R.k]

lemma frost {e} (r : T.Rim e) (fr : Sifting R.k R.p) (i : C.Site) :
    ∃ j, ∃ f : C.Road i j, Frost f := by
  obtain ⟨h,_,⟨P,p,U⟩,Q,q,V⟩ := r
  obtain ⟨j,f,p₁,q₁⟩ := rise i p q
  obtain ⟨l,g,p₂,q₂⟩ := rise j p q
  refine ⟨_,g.comp f, ?_⟩
  intro n x d
  change Brittle _ _ ((g.eye.trans f.eye).kPull _)
  rw [Map.kPull_trans,f.through,g.through]
  apply Brittle.pull
  let z : l.X.gd.Pixel := plot (e _)
  let w : l.X.gd.Pixel := ⟨closure z.setᶜ,isClosed_closure,
    z.stable.compl.closure ((h _).2.1.arr (h _).1).2⟩
  refine ⟨z,w,?_,StepIce.cracks fr q₁ q₂ d _ (V _),StepIce.cracks fr p₁ p₂ d _ (U _)⟩
  refine top_unique (fun a _ => (em (a ∈ z.set)).imp_right ?_)
  exact fun g => subset_closure (show a ∈ z.setᶜ from g)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
