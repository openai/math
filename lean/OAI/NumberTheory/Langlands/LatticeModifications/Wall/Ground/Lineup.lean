module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowPost
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelSlice
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Nest

/-!
Frame schedules and cropping panels.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Ground
open _root_.OAI.NumberTheory.Langlands.Witt

variable (G : Ground) {X Y : Space G.k}

variable {ι κ σ : Type}
abbrev Blocks (w : List (Step G.n G.E)) :=
  (i : Fin w.length) × (w.get i).UpperIdx

structure Schedule (w : List (Step G.n G.E)) (ι σ : Type) where
  front : ι → σ
  leg : ∀ i : Fin w.length, (w.get i).UpperIdx → σ
  full : Function.Bijective (Sum.elim front (fun p : G.Blocks w => leg p.1 p.2))

namespace Schedule
variable {G} {s : Step G.n G.E} {w : List (Step G.n G.E)}

lemma nil (l : G.Schedule [] ι σ) : Function.Bijective l.front := by
  refine ⟨fun _ _ h => Sum.inl.inj (l.full.left (a₁ := .inl _) (a₂ := .inl _) h), fun y => ?_⟩
  obtain ⟨x|⟨i,_⟩,h⟩ := l.full.right y
  · exact ⟨_,h⟩
  · exact Fin.elim0 i

variable (l : G.Schedule (s::w) ι σ)

set_option backward.isDefEq.respectTransparency.types false in
def next : G.Schedule w (ι ⊕ s.UpperIdx) σ where
  front := Sum.elim l.front (l.leg 0)
  leg i := l.leg i.succ
  full := by
    let e : s.UpperIdx ⊕ G.Blocks w ≃ G.Blocks (s::w) :=
      { toFun := Sum.elim (fun a => ⟨0,a⟩) (fun b => ⟨b.1.succ,b.2⟩)
        invFun := fun b => Fin.cases (motive:=fun i => ((s::w).get i).UpperIdx → _)
          Sum.inl (fun i x => Sum.inr ⟨i,x⟩) b.1 b.2
        left_inv := by rintro (x|⟨i,x⟩) <;> simp
        right_inv := by rintro ⟨i,x⟩; cases i using Fin.cases <;> simp }
    let c := (Equiv.sumAssoc ι _ _).trans (Equiv.sumCongr (Equiv.refl _) e)
    convert l.full.comp c.bijective using 1
    ext ((a|a)|a) <;> rfl

end Schedule

-- split zero extension
set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
noncomputable def fill (l : G.Schedule w ι σ) : G.meadow ι ⟶ G.meadow σ where
  app x i := Sum.elim x (fun _ => 0) ((Equiv.ofBijective _ l.full).symm i)
  naturality φ x := by
    funext i
    change Sum.elim _ _ _ = core.map G.p φ (Sum.elim _ _ ((Equiv.ofBijective _ l.full).symm i))
    cases ((Equiv.ofBijective _ l.full).symm i)
    · rfl
    · exact (map_zero (core.map G.p φ).hom).symm

lemma fill_front {w : List (Step G.n G.E)} (l : G.Schedule w ι σ) :
    G.fill l ≫ meadow.reindex l.front = 𝟙 _ := by
  ext A x
  funext i
  let e := Equiv.ofBijective _ l.full
  change Sum.elim x _ (e.symm (e (.inl i))) = x i
  rw [Equiv.symm_apply_apply]; rfl


variable {s : Step G.n G.E} {w : List (Step G.n G.E)}

structure Film (l : G.Schedule w ι σ) (z : G.meadow σ ⟶ chain G.p G.k w) where
  g {A : CommAlgCat.{0} G.k} [PerfectRing A G.p] :
    G.meadow σ A → Fin w.length → Gauge G.n G.E (Ghost G.p A)
  natural {A B : CommAlgCat.{0} G.k} [PerfectRing A G.p] [PerfectRing B G.p]
    (φ : A ⟶ B) x i :
    g ((G.meadow σ).map φ x) i = Gauge.map (Ghost.map φ.hom.toRingHom) (g x i)
  earlier {A : CommAlgCat.{0} G.k} [PerfectRing A G.p] (x y : G.meadow σ A) (i) :
    (∀ a, x (l.front a) = y (l.front a)) →
    (∀ j < i, ∀ a, x (l.leg j a) = y (l.leg j a)) → g x i = g y i
  src {A : CommAlgCat.{0} G.k} [PerfectRing A G.p] (x : G.meadow σ A) (i : Fin w.length) :
    (z.app x).v i = (Lats.ofFrame (g x i)).pt
  tgt {A : CommAlgCat.{0} G.k} [PerfectRing A G.p] (x : G.meadow σ A) (i : Fin w.length) :
    (z.app x).v (i+1 : ℕ) = (Lats.ofFrame (g x i *
      Gauge.map (algebraMap (WittVector G.p A) _) ((w.get i).upper fun a =>
        WittVector.teichmuller _ (core.proj G.p A (x (l.leg i a)))) *
      (w.get i).diag (Lat.power G.p A 1))).pt

namespace Film
variable {G} {l : G.Schedule (s::w) ι σ} {z : G.meadow σ ⟶ chain G.p G.k (s::w)}
    (F : G.Film l z)

def next (F : G.Film l z) : G.Film l.next (z ≫ chain.right _ _ [s] w) where
  g x i := F.g x i.succ
  natural φ x i := F.natural φ x _
  earlier x y i h g := by
    refine F.earlier _ _ _ (fun a => h (.inl a)) ?_
    intro j hj
    cases j using Fin.cases with
    | zero => exact fun a => h (.inr a)
    | succ j => exact g j (by simpa using hj)
  src x i := by
    change (chain.right _ _ [s] w ≫ chain.vertex _ _ _ _).app _ = _
    rw [chain.right_vertex, List.length_singleton, add_comm]
    exact F.src x i.succ
  tgt x i := by
    change (chain.right _ _ [s] w ≫ chain.vertex _ _ _ _).app _ = _
    rw [chain.right_vertex, List.length_singleton, add_comm]
    exact F.tgt x i.succ

include F
lemma head_crop :
    meadow.reindex l.next.front ≫ G.fill l.next ≫ z ≫ chain.left _ _ [s] w =
      z ≫ chain.left _ _ [s] w := by
  apply chain.hom_ext_of_le
  intro i hi
  simp only [Category.assoc]
  erw [chain.left_vertex hi]
  apply PerfectLocal.hom_ext G.p
  intro A _ x
  let y := (G.fill l.next).app ((meadow.reindex l.next.front).app x)
  have e (a) : y (l.next.front a) = x (l.next.front a) :=
    congrFun (congrArg (·.app ((meadow.reindex l.next.front).app x)) (G.fill_front l.next)) a
  have g := F.earlier y x 0 (fun a => e (.inl a)) (by simp)
  have c (a) : y (l.leg 0 a) = x (l.leg 0 a) := e (.inr a)
  rcases (show i=0 ∨ i=1 by simp at hi; omega) with rfl|rfl
  · exact (F.src y 0).trans (by rw [g]; exact (F.src x 0).symm)
  · exact (F.tgt y 0).trans (by rw [g]; simp only [c]; exact (F.tgt x 0).symm)

omit F

local notation "crop" => G.fill l.next
local notation "p" => meadow.reindex (G:=G) (Sum.inl : ι → ι ⊕ s.UpperIdx)
local notation "b" => meadow.reindex (G:=G) (Sum.inr : s.UpperIdx → ι ⊕ s.UpperIdx)

lemma split_upper : Rect p b :=
  G.meadowSquare (by simpa using (Equiv.refl (ι ⊕ s.UpperIdx)).bijective)

variable (u : G.meadow ι ⟶ latSpace G.p G.k G.n G.E)
    (hu : z ≫ chain.src .. = meadow.reindex l.front ≫ u)

include hu
def head (hu : z ≫ chain.src .. = meadow.reindex l.front ≫ u) :
    G.meadow (ι ⊕ s.UpperIdx) ⟶ pb (chain.src _ _ [s]) u :=
  pb.lift (crop ≫ z ≫ chain.left _ _ [s] w) p (by
    simp only [Category.assoc]
    erw [chain.left_src, hu]
    change crop ≫ (meadow.reindex l.next.front ≫ p) ≫ u = p ≫ u
    rw [Category.assoc,← Category.assoc,fill_front,Category.id_comp])

def head_panel (F : G.Film l z) :
    PanelSlice s (G.oval p b) (head u hu) where
  over := rfl
  pe := G.oval_pe split_upper.flip
  g x := F.g ((G.fill l).app x) 0
  natural φ x := by rw [Hom.naturality]; exact F.natural ..
  base x := by
    have m : G.fill l ≫ z ≫ chain.src .. = u := by
      rw [hu,← Category.assoc,fill_front,Category.id_comp]
    rw [← m, ← chain.vertex_zero]
    exact F.src ((G.fill l).app x) 0
  target y := by
    rename_i A _
    have a := congrArg (·.app y) (G.fill_front l.next)
    have g := F.earlier ((crop).app y) ((G.fill l).app ((p).app y)) 0
      (fun i => (congrFun a (.inl i)).trans
        (congrFun (congrArg (·.app ((p).app y)) (G.fill_front l)) i).symm)
      (by simp)
    have c i : core.proj G.p A ((crop).app y (l.leg 0 i)) =
        ((G.oval p b).app y).2 i := by
      change _ = ((G.meadowFlat _).app ((b).app y)).2 i
      rw [meadowFlat_app]
      exact congrArg (core.proj ..) (congrFun a (.inr i))
    refine ((head u hu).app y).1.1.v_length.symm.trans ?_
    change (chain.left _ _ [s] w ≫ chain.vertex _ _ _ 1).app (z.app ((crop).app y)) = _
    rw [chain.left_vertex (by simp)]
    exact (F.tgt ((crop).app y) 0).trans (by rw [g]; simp only [c]; rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Film
