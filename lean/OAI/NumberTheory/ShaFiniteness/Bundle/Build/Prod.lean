module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Square
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Basic
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Interval

/-!
# Binary products of charts
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} {F G : K.Face}

namespace Chart


variable (A : K.Chart F) (B : K.Chart G)

def pLeft : (A.num.prod B.num).sub ⟶ₒ A.num.sub :=
  (A.big.obj.fst B.big.obj).subMap _ _ (Obj.Hom.map_le.mpr fun _ hx => hx.1)
def pRight : (A.num.prod B.num).sub ⟶ₒ B.num.sub :=
  (A.big.obj.snd B.big.obj).subMap _ _ (Obj.Hom.map_le.mpr fun _ hx => hx.2)

def pPair (x : A.num.sub) (y : B.num.sub) : (A.num.prod B.num).sub :=
  ⟨(x.1,y.1),x.2,y.2⟩

abbrev prodSub (v) := (K.prod A.label B.label).red v (A.num.prod B.num)

variable [K.Law]

theorem mem_prodSub (v x) : x ∈ A.prodSub B v ↔
    x.1 ∈ A.big.red v A.num ∧ x.2 ∈ B.big.red v B.num := by
  rw [prodSub,red_prod]
  rfl

def qLeft (v) : (A.prodSub B v).sub ⟶ₜ (A.big.red v A.num).sub :=
  ((A.big.loc v).fst _).subMap _ _ fun x hx => ((A.mem_prodSub B v x).mp hx).1
def qRight (v) : (A.prodSub B v).sub ⟶ₜ (B.big.red v B.num).sub :=
  ((A.big.loc v).snd _).subMap _ _ fun x hx => ((A.mem_prodSub B v x).mp hx).2

def qPair (v) (x : (A.big.red v A.num).sub) (y : (B.big.red v B.num).sub) :
    (A.prodSub B v).sub :=
  ⟨(x.1,y.1),(A.mem_prodSub B v _).mpr ⟨x.2,y.2⟩⟩

@[implicit_reducible]
def prodFrame : K.Frame (F.obj ×ₒ G.obj) (fun v => F.loc v ×ₜ G.loc v)
    (fun v => (F.base v).prod (G.base v)) where
  big := _
  label := (K.prod A.label B.label).label
  num := A.num.prod B.num
  p := (A.p.comp (A.pLeft B)).prod (B.p.comp (A.pRight B))
  q v := ((A.q v).comp (A.qLeft B v)).prod ((B.q v).comp (A.qRight B v))
  surj := by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := A.surj x
    obtain ⟨y,rfl⟩ := B.surj y
    exact ⟨A.pPair B x y,rfl⟩
  onto v := by
    constructor
    · intro x hx
      exact ⟨(A.onto v).sends (x := A.qLeft B v x) hx.1,(B.onto v).sends (x := A.qRight B v x) hx.2⟩
    rintro ⟨x,y⟩ h
    obtain ⟨x,hx,rfl⟩ := (A.onto v).lift _ (show x ∈ F.base v from h.1)
    obtain ⟨y,hy,rfl⟩ := (B.onto v).lift _ (show y ∈ G.base v from h.2)
    exact ⟨A.qPair B v x y,⟨hx,hy⟩,rfl⟩

theorem prodFrame_bot : (A.prodFrame B).pre ⊥ = (A.pre ⊥).prod (B.pre ⊥) := by
  apply le_antisymm
  · refine Obj.Hom.map_le.mpr fun x hx => ?_
    have e : (A.p (A.pLeft B x), B.p (A.pRight B x)) = (0,0) := hx
    exact ⟨(A.mem_pre ⊥ (A.pLeft B x)).mpr (congrArg Prod.fst e),
      (B.mem_pre ⊥ (A.pRight B x)).mpr (congrArg Prod.snd e)⟩
  rintro ⟨x,y⟩ h
  obtain ⟨x,hx,rfl⟩ := Obj.Hom.mem_map.mp (show x ∈ A.pre ⊥ from h.1)
  obtain ⟨y,hy,rfl⟩ := Obj.Hom.mem_map.mp (show y ∈ B.pre ⊥ from h.2)
  exact ((A.prodFrame B).mem_pre ⊥ (A.pPair B x y)).mpr (Prod.ext hx hy)

theorem prodValid : (A.prodFrame B).Valid where
  upper := by
    change K.d (K.prod A.label B.label).label (A.num.prod B.num) ≠ ⊥
    simp [d_prod,A.valid.upper,B.valid.upper]
  lower := by
    rw [A.prodFrame_bot]
    change K.d (K.prod A.label B.label).label _ ≠ ⊥
    simp [d_prod,A.valid.lower,B.valid.lower]
  kernel v x := by
    rw [A.prodFrame_bot]
    change _ ↔ x.1 ∈ (K.prod A.label B.label).red v _
    rw [red_prod]
    exact Prod.ext_iff.trans (and_congr (A.valid.kernel v (A.qLeft B v x))
      (B.valid.kernel v (A.qRight B v x)))

abbrev prod := (A.prodValid B).ink

theorem fst : (A.prod B).label.Arrow A (F.obj.fst G.obj)
    (fun v => (F.loc v).fst (G.loc v)) :=
  ⟨_,_,Law.fst A.label B.label,fun x => ⟨A.pLeft B x,rfl,rfl⟩,
    fun v x => ⟨A.qLeft B v x,rfl,rfl⟩⟩

theorem snd : (A.prod B).label.Arrow B (F.obj.snd G.obj)
    (fun v => (F.loc v).snd (G.loc v)) :=
  ⟨_,_,Law.snd A.label B.label,fun x => ⟨A.pRight B x,rfl,rfl⟩,
    fun v x => ⟨A.qRight B v x,rfl,rfl⟩⟩

theorem inl : A.Arrow (A.prod B).label (F.obj.inl G.obj)
    (fun v => (F.loc v).inl (G.loc v)) :=
  ⟨_,_,Law.inl A.label B.label,
    fun x => ⟨A.pPair B x 0,rfl,Prod.ext rfl (map_zero B.p).symm⟩,
    fun v x => ⟨A.qPair B v x 0,rfl,Prod.ext rfl (map_zero (B.q v)).symm⟩⟩

theorem inr : B.Arrow (A.prod B).label (F.obj.inr G.obj)
    (fun v => (F.loc v).inr (G.loc v)) :=
  ⟨_,_,Law.inr A.label B.label,
    fun x => ⟨A.pPair B 0 x,rfl,Prod.ext (map_zero A.p).symm rfl⟩,
    fun v x => ⟨A.qPair B v 0 x,rfl,Prod.ext (map_zero (A.q v)).symm rfl⟩⟩

end Chart
end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
