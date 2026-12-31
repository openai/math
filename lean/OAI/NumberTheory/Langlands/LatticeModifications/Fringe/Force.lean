module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Stroke
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.EQCPic

/-!
# Universally full and faithful on bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {I : Type} {Z : I → Space k} {f : ∀ i, Z i ⟶ X}

def Whole (f : ∀ i, Z i ⟶ X) : Prop :=
  ∀ ⦃M N : QC X⦄, M.IsBundle → N.IsBundle →
    Function.Bijective (fun u : M ⟶ N => fun i => (QC.pull (f i)).map u)

variable (p) in
def Force (f : ∀ i, Z i ⟶ X) : Prop :=
  ∀ ⦃Y : Space k⦄ [PerfectLocal p Y] ⦃g : Y ⟶ X⦄
    ⦃Z' : I → Space k⦄ ⦃f' : ∀ i, Z' i ⟶ Y⦄ ⦃a : ∀ i, Z' i ⟶ Z i⦄,
    (∀ i, IsPullback (a i) (f' i) (f i) g) → Whole f'

lemma Force.detect [PerfectLocal p Y] (F : Force p f) (g : Y ⟶ X)
    {M N : QC Y} (m : M.IsBundle) (n : N.IsBundle) {u v : M ⟶ N}
    (e : ∀ i {A} (y : Y A) (x : Z i A), (f i).app x = g.app y → ∀ t, u.app y t = v.app y t) :
    u = v := by
  have w := F (fun i => pb.isPullback (f i) g)
  refine (w m n).1 (funext fun i => QC.hom_ext (fun A xy t => ?_))
  exact e i _ _ xy.property t

variable [PerfectLocal p X]

lemma Force.whole (F : Force p f) : Whole f :=
  F (fun i => IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := f i) (f := f i)
    (g := 𝟙 _) ⟨rfl⟩)

namespace Stroke

variable [PerfectLocal p G.arr] {M : QC X}

lemma laws (F : Force p f) (m : M.IsBundle) {s : Stroke G M}
    (h : ∀ i {A} (x : Z i A), s.LawsAt ((f i).app x)) :
    s.Laws := by
  have eh : s.probe (a := G.id) (x := 𝟙 X) (y := 𝟙 X) (fun x => G.edge_id x) = 𝟙 _ := by
    apply F.detect (𝟙 X) m m
    intro i A y x e
    change (f i).app x = y at e
    subst y
    exact (h i x).1
  let a := pb.fst G.tgt G.src
  let b := pb.snd G.tgt G.src
  let c : pb G.tgt G.src ⟶ G.arr := {
    app t := G.comp (a.app t) (b.app t) t.property
    naturality φ t := (G.map_comp φ ..).symm
  }
  let x := a ≫ G.src
  let y := a ≫ G.tgt
  let z := b ≫ G.tgt
  let u := s.probe (a := a) (x := x) (y := y) (fun _ => ⟨rfl,rfl⟩)
  let v := s.probe (a := b) (x := y) (y := z) (fun t => ⟨t.property.symm,rfl⟩)
  let w := s.probe (a := c) (x := x) (y := z) (fun _ => ⟨G.src_comp ..,G.tgt_comp ..⟩)
  have eq : u ≫ v = w := by
    apply F.detect x (m.pull x) (m.pull z)
    intro i A t X' e
    have H : s.LawsAt (x.app t) := e ▸ h i X'
    have r := H.2
    exact @r _ _ (a.app t) (b.app t) (c.app t)
      ⟨rfl,rfl⟩ ⟨t.property.symm,rfl⟩ ⟨G.src_comp ..,G.tgt_comp ..⟩ rfl
  intro A X'
  constructor
  · intro t
    exact congrArg (fun g : sub (𝟙 X) M ⟶ _ => g.app X' t) eh
  · rintro Y' Z' a' b' c' ⟨rfl,rfl⟩ hb _ rfl t
    obtain rfl := hb.tgt
    exact congrArg (fun g : sub x M ⟶ sub z M => g.app ⟨(a',b'),hb.src.symm⟩ t) eq

omit [PerfectLocal p X] in
lemma respects (F : Force p f) {N : QC X} (m : M.IsBundle) (n : N.IsBundle)
    {s : Stroke G M} {t : Stroke G N} {u : M ⟶ N}
    (h : ∀ i {A} (x : Z i A) {y a} (h : G.Edge a ((f i).app x) y) v,
      u.app y (s.run h v) = t.run h (u.app _ v)) :
    ∀ {A : CommAlgCat.{0} k} {x y : X A} {a} (h : G.Edge a x y) v,
      u.app y (s.run h v) = t.run h (u.app x v) := by
  have e : s.mark ≫ (QC.pull G.tgt).map u = (QC.pull G.src).map u ≫ t.mark := by
    apply F.detect G.src (m.pull _) (n.pull _)
    intro i A a x e
    have hx : ∀ {y} (ha : G.Edge a ((f i).app x) y) v,
        u.app y (s.run ha v) = t.run ha (u.app _ v) := h i x
    rw [e] at hx
    exact hx ⟨rfl,rfl⟩
  rintro A x y a ⟨rfl,rfl⟩ v
  exact congrArg (fun g : sub G.src M ⟶ sub G.tgt N => g.app a v) e

end Stroke

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
