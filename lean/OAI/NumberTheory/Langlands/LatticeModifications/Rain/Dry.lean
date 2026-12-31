module

public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.TileClearing
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Immersion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rain

open Langlands

open Langlands.AG Space _root_.CategoryTheory

variable {k : Type} [Field k] (p : ℕ) {X Y T : Space k}

def Dry (X : Space k) : Prop :=
  ∀ ⦃A⦄ (x : X A), FLocal A fun φ =>
    ∃ B : CommAlgCat.{0} k, ∃ _ : PerfectRing B p, ∃ y : X B, ∃ ψ, X.map ψ y = X.map φ x

variable [Fact p.Prime] [CharP k p] [PerfectRing k p] [ChartedAPI k]

omit [ChartedAPI k] in
private lemma dryScheme (X : Space k) [IsPerfect p X] [IsScheme X] : Dry p X := by
  intro A x
  exact ((PerfectLocal.zarEquiv (p := p)).surj x).fpqc.mono fun φ ⟨y,e⟩ =>
    ⟨_, inferInstanceAs (PerfectRing (core p _) p),y,core.proj p _,e⟩

lemma dryChart (h : Charted X) : Dry p X := by
  obtain ⟨U,f,c,l⟩ := h.atlas_fpqc
  have := c.domain.qcSepScheme
  have := c.domain.charted.isPerfect p
  intro A x
  refine (l x).bind ?_
  rintro B φ ⟨y,e⟩
  refine (dryScheme p U y).mono ?_
  rintro _ ψ ⟨C,hC,z,i,h⟩
  exact ⟨C,hC,f.app z,i,by rw [← f.naturality,h,f.naturality,e,map_comp]⟩

private lemma dryOverlap (h : Charted T) {A B : CommAlgCat.{0} k}
    [PerfectRing A p] [PerfectRing B p] (a : Spec A ⟶ T) (b : Spec B ⟶ T) :
    Dry p (pb a b) := by
  have ra : Representable a :=
    Diag.cancel Representable (representable _) h.diagonal.representable
  have : IsScheme (pb a b) := (ra.pb_snd b).scheme
  have := h.isPerfect p
  have : IsPerfect p (pb a b) := (pb.isPullback a b).isPerfect p
  exact dryScheme p (pb a b)

lemma dryPB (h : Charted T) (f : X ⟶ T) (g : Y ⟶ T)
    (hx : Dry p X) (hy : Dry p Y) : Dry p (pb f g) := by
  intro A z
  refine ((hx z.1.1).and (hy z.1.2)).bind ?_
  rintro B φ ⟨⟨C,hC,x,u,ex⟩,⟨D,hD,y,v,ey⟩⟩
  let a := ofPoint x ≫ f
  let b := ofPoint y ≫ g
  let q : (pb a b) B := ⟨(u,v),show f.app (X.map u x) = g.app (Y.map v y) by
    rw [ex,ey,f.naturality,g.naturality,z.2]⟩
  let m : pb a b ⟶ pb f g := pb.lift (pb.fst a b ≫ ofPoint x) (pb.snd a b ≫ ofPoint y)
    (pb.condition a b)
  have em : m.app q = (pb f g).map φ z := Subtype.ext (Prod.ext ex ey)
  exact (dryOverlap p h a b q).mono fun ψ ⟨E,hE,w,i,e⟩ =>
    ⟨E,hE,m.app w,i,by rw [← m.naturality,e,m.naturality,em,map_comp]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rain
