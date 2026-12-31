module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Shelter
public import OAI.NumberTheory.Langlands.AG.GD.Refuge.RefugeRestrict
public import OAI.NumberTheory.Langlands.AG.GD.Refuge.RefugeSpans
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform

/-! # Heating a pixel -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City S σ T} {i j : C.Site}

abbrev Site.cap (i : C.Site) : i.Q.Pixel := ⟨_,i.view.closed,i.view.stable⟩

def Warm (f : C.Road i j) (L : ELine i.Q.gd) :=
  ∃ s : GD.Refuge (j.cap.map.trans f.ref.map), s.Polar L

abbrev Bright (i : C.Site) (L : ELine i.Q.gd) :=
  EPicR.cls L ∈ i.Q.gd.positive

lemma Bright.warm [C.Wealthy] {L} (h : Bright i L) :
    ∃ j, ∃ f : C.Road i j, Warm f L ∧ Bright j (L.pull f.ref.map) :=
  let ⟨b,j,f,a,h⟩ := Wealthy.haven i.2 L h
  ⟨⟨b,j⟩,f,h,a⟩

lemma sheltered_of [C.Wealthy] : C.Sheltered := by
  intro i
  obtain ⟨L,h,v⟩ := Wealthy.lights i.2
  obtain ⟨j,f,g,_⟩ := Bright.warm (i:=i) h
  exact ⟨L,v,j,f,.nook (z:=j.cap) g⟩

variable {c : j.Q.Pixel}
  [ChartedAPI R.k] [AmpleAPI]
  {f : C.Road i j} {L : ELine i.Q.gd}
  {z : i.Q.Pixel} {t : j.Q.Pixel}

lemma Nook.portal (h : Nook f L c) (a : t ≤ f.pixel z)
    {X : Space R.k} {G : GD X} {g : X ⟶ t.space} (u : GD.Map G t.gd g)
    (x : Reduced X) (m : ∀ p, ptMap (g ≫ t.inc) p ∈ c.set) :
    ∃ s : GD.Refuge (u.trans (f.toGD a)), s.Polar (L.pull z.map) := by
  obtain ⟨s,r⟩ := h
  let b := c.liftMap x (u.trans t.map) m
  obtain ⟨s₁,r₁⟩ := (s.pre b).restrict (r.pre _) x z fun p =>
    show ptMap ((g ≫ t.inc) ≫ f.ref.sp) p ∈ z.set from by
      rw [Category.assoc,ptMap_comp]; exact GD.Pixel.inc_mem a _
  refine ⟨⟨_,s₁.pqp,s₁.proper,s₁.r,s₁.zar,_,s₁.map,⟨?_⟩⟩,r₁⟩
  exact s₁.agrees.some.trans (.intoRestriction (.ofEq rfl rfl))

lemma Warm.portal (h : Warm f L) (a : t ≤ f.pixel z)
    {X : Space R.k} {G : GD X} {g : X ⟶ t.space} (u : GD.Map G t.gd g)
    (x : Reduced X) (m : ∀ p, ptMap g p ∈ (j.spot t).cap) :
    ∃ s : GD.Refuge (u.trans (f.toGD a)), s.Polar (L.pull z.map) :=
  Nook.portal (c:=j.cap) h a u x fun p => by rw [ptMap_comp]; exact m p

lemma Nook.spans (h : Nook f L c) (a : t ≤ f.pixel z)
    {M : EQC z.gd} (w : M.val.IsFinite) :
    ∃ p : ℤ, ∃ n, ((EQC.pull (c.pull t.map).map).obj
      (((EQC.pull (f.toGD a)).obj M).tensor
        ((((L.pull z.map).pull (f.toGD a)).pow p).sheaf))).Spans n := by
  let d := c.pull t.map
  obtain ⟨_,r⟩ := h.portal a d.map d.reduced fun p => by
    rw [ptMap_comp]; exact d.mem p
  exact (r.spans M w).exists

lemma Warm.spans (h : Warm f L) (a : t ≤ f.pixel z)
    {M : EQC z.gd} (w : M.val.IsFinite) :
    ∃ p : ℤ, ∃ n, ((EQC.pull (j.spot t).capIncl).obj
      (((EQC.pull (f.toGD a)).obj M).tensor
        ((((L.pull z.map).pull (f.toGD a)).pow p).sheaf))).Spans n :=
  Nook.spans (c:=j.cap) h a w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
