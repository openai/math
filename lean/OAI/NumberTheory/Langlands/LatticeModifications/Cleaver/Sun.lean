module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Positive

/-! # Matching in sunlight -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Cache Rees _root_.CategoryTheory Filter DG

variable {K : Type} [GeneralizedBooleanAlgebra K]
variable {D : DGCat.{0}}
variable {r t : Row K D.Obj} {f : r.src ≅ t.src}
variable {s : Scanner D} {Ω : K}


/-- At one illuminated point. -/
structure Sun (Ω : K) (L : Metal) (R T : Row K L.C.Obj) (F : R.src ≅ T.src) : Prop where
  old : Rich Ω L R
  new : Rich Ω L T
  warm : R.Both (L.price.Icc 0 0)
  bright : T.Both (L.price.Icc 0 0)
  matchRow : ∃ g : R ≅ T, g.hom.src = F.hom

def Sunny (s : Scanner D) (Ω : K) (r t : Row K D.Obj) (f : r.src ≅ t.src) :=
  ∀ᶠ i in s.high,
    Sun Ω s.L (r.map (s.read i)) (t.map (s.read i)) ((s.read i).mapIso f)

namespace Sun

variable {L : Metal} {R T : Row K L.C.Obj} {F : R.src ≅ T.src}

theorem symm (h : Sun Ω L R T F) : Sun Ω L T R F.symm := by
  obtain ⟨g,eq⟩ := h.matchRow
  have i : Row.srcIso g = F := Iso.ext eq
  exact ⟨h.new,h.old,h.bright,h.warm,g.symm,congrArg Iso.inv i⟩

end Sun
namespace Sunny

theorem symm (h : Sunny s Ω r t f) : Sunny s Ω t r f.symm :=
  h.mono fun _ x => x.symm

theorem old (h : Sunny s Ω r t f) : s.Fat Ω r :=
  h.mono fun _ x => x.old

theorem warm (h : Sunny s Ω r t f) : r.Both s.Warm :=
  ⟨h.mono fun _ x => x.warm.1, h.mono fun _ x => x.warm.2⟩

variable (v : s.Good)
include v

theorem extend (h : Sunny s Ω r t f) : r.Pass t f.hom := by
  apply (v.extend f.hom h.old h.symm.warm.2 _).exists
  filter_upwards [h] with i x
  obtain ⟨g,eq⟩ := x.matchRow
  exact ⟨g.hom,eq⟩

theorem unique (h : Sunny s Ω r t f) {q : Row K D.Obj} (w : s.Warm q.tgt)
    {a b : r ⟶ q} (eq : a.src = b.src) :
    a = b :=
  (v.extend b.src h.old w
    (Eventually.of_forall fun i => ⟨Row.mapHom b (s.read i),rfl⟩)).unique eq rfl

theorem iso (h : Sunny s Ω r t f) : ∃ g : r ≅ t, g.hom.src = f.hom := by
  obtain ⟨a,j⟩ := h.extend v
  obtain ⟨b,k⟩ := h.symm.extend v
  refine ⟨⟨a,b,h.unique v h.warm.2 ?_,h.symm.unique v h.symm.warm.2 ?_⟩,j⟩ <;>
    simp [j,k]

end Sunny
variable {C : Type} [SmallCategory C]

def Daylit (s : Scanner D) (Ω : K) (r t : Row K (C ⥤ D.Obj)) :=
  ∃ f : r.src ≅ t.src, ∀ a, Sunny s Ω (r.app a) (t.app a) (f.app a)

namespace Daylit

variable {r t : Row K (C ⥤ D.Obj)}

theorem symm (h : Daylit s Ω r t) : Daylit s Ω t r :=
  let ⟨f,u⟩ := h
  ⟨f.symm,fun a => (u a).symm⟩

variable (v : s.Good)
include v

theorem quiet (h : Daylit s Ω r t) : r.Across Quiet r := by
  obtain ⟨_,u⟩ := h
  have w : r.Both (fun F => ∀ a, s.Warm (F.obj a)) :=
    ⟨fun a => (u a).warm.1, fun a => (u a).warm.2⟩
  exact w.mono fun _ x => w.mono fun _ y a b => v.noNeg (x a) (y b)

theorem iso (h : Daylit s Ω r t) : Nonempty (r ≅ t) := by
  obtain ⟨f,u⟩ := h
  choose g eq using fun a => (u a).iso v
  refine ⟨Row.isoMkApp g fun {a b} j => (u a).unique v (u b).symm.warm.2 ?_⟩
  rw [Row.comp_src, Row.comp_src, eq, eq]
  exact f.hom.naturality j

end Daylit
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
