/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Flag

/-!
# Cutwise operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}

variable {κ₁ : HX.Sig G} {D : HX G κ₁} {κ₂ : HX.Sig G} {E : HX G κ₂} {V : C.Obj} {W : D.Obj} {U : E.Obj} {s : Grain G} {a b : ℝˢ}

/-- Monotone, endpoint-preserving legal map between subobject lattices. -/
structure CutMap (V : C.Obj) (W : D.Obj) where
  toFun : V.Sub → W.Sub
  mono : Monotone toFun
  bot : toFun ⊥ = ⊥
  top : toFun ⊤ = ⊤
  legal : Legal toFun

namespace Obj.Flag

structure ZipOK (f : V.Sub → W.Sub → U.Sub) : Prop where
  mono {x y x' y'} : x ≤ x' → y ≤ y' → f x y ≤ f x' y'
  bot : f ⊥ ⊥ = ⊥
  top : f ⊤ ⊤ = ⊤

section
variable {X : V.Flag} {Y : W.Flag} {f : V.Sub → W.Sub → U.Sub}

theorem ZipOK.grained (h : ZipOK f) (hx : X.On s) (hy : Y.On s) :
    Grained (fun t => f (X.cut t) (Y.cut t)) s where
  le k := h.mono (hx.le k) (hy.le k)
  full k := by rw [hx.full k,hy.full k,h.top]
  empty k := by rw [hx.empty k,hy.empty k,h.bot]

def zip (X : V.Flag) (Y : W.Flag) (f : V.Sub → W.Sub → U.Sub)
    (h : ZipOK f) (l : Legal f := by legal) : U.Flag :=
  ⟨_, by legal,
    let ⟨_,x⟩ := X.grain
    let ⟨_,y⟩ := Y.grain
    ⟨_,h.grained (x.mono Grain.subset_union_left) (y.mono Grain.subset_union_right)⟩⟩

variable {h : ZipOK f} {l : Legal f}

@[simp] theorem cut_zip (t) : (X.zip Y f h l).cut t = f (X.cut t) (Y.cut t) := rfl

theorem On.zip (hx : X.On s) (hy : Y.On s) : (X.zip Y f h l).On s :=
  h.grained hx hy

theorem Within.zip (hx : X.Within a b) (hy : Y.Within a b) :
    (X.zip Y f h l).Within a b where
  low k := by rw [cut_zip,hx.low k,hy.low k,h.top]
  high k := by rw [cut_zip,hx.high k,hy.high k,h.bot]

end

@[legal] theorem legal_zip : Legal (@zip G κ C κ₁ D κ₂ E) := by
  legal_intro I V' hV W' hW U' hU X hx Y hy f hf h hh l hl
  obtain ⟨r,_,x⟩ := grains hx.asLegal
  obtain ⟨t,_,y⟩ := grains hy.asLegal
  refine plot_of (fun i => r i ∪ t i) (fun i =>
    ((x i).mono Grain.subset_union_left).zip ((y i).mono Grain.subset_union_right)) ?_
  change Plot (fun i z => f i ((X i).cut z) ((Y i).cut z))
  legal

instance : Min V.Flag := ⟨fun X Y => X.zip Y (· ⊓ ·)
  ⟨fun x y => inf_le_inf x y, inf_idem _, inf_idem _⟩⟩

instance : Max V.Flag := ⟨fun X Y => X.zip Y (· ⊔ ·)
  ⟨fun x y => sup_le_sup x y, sup_idem _, sup_idem _⟩⟩

instance : Lattice V.Flag where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ x y t := le_inf (x t) (y t)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ x y t := sup_le (x t) (y t)

variable {X Y : V.Flag}

@[simp] theorem cut_inf (X Y : V.Flag) (t) : (X ⊓ Y).cut t = X.cut t ⊓ Y.cut t := rfl

@[legal] theorem legal_inf : Legal (fun (V : C.Obj) (X Y : V.Flag) => X ⊓ Y) := by legal

theorem On.inf (hx : X.On s) (hy : Y.On s) : (X ⊓ Y).On s := hx.zip hy

theorem Within.inf (hx : X.Within a b) (hy : Y.Within a b) :
    (X ⊓ Y).Within a b := hx.zip hy


@[simp] theorem cut_sup (X Y : V.Flag) (t) : (X ⊔ Y).cut t = X.cut t ⊔ Y.cut t := rfl

@[legal] theorem legal_sup : Legal (fun (V : C.Obj) (X Y : V.Flag) => X ⊔ Y) := by legal

theorem On.sup (hx : X.On s) (hy : Y.On s) : (X ⊔ Y).On s := hx.zip hy

theorem Within.sup (hx : X.Within a b) (hy : Y.Within a b) :
    (X ⊔ Y).Within a b := hx.zip hy

instance : IsModularLattice V.Flag where
  sup_inf_le_assoc_of_le := by
    intro X Y Z h t
    exact IsModularLattice.sup_inf_le_assoc_of_le _ (h t)

end Obj.Flag

namespace CutMap

instance : CoeFun (CutMap V W) (fun _ => V.Sub → W.Sub) := ⟨toFun⟩

attribute [simp] bot top

instance : Law (CutMap V W) (C.zoneSpace.hom D.zoneSpace) := Law.pull toFun
instance : AllLegal (CutMap V W) := ⟨fun f => f.legal⟩

@[legal] theorem legal_mk : Legal (@CutMap.mk G κ C κ₁ D) := by
  legal_intro I V' hV W' hW f hf m hm b' hb t ht l hl
  exact hf

@[legal] theorem legal_toFun : Legal (@toFun G κ C κ₁ D) := by
  legal_intro I V' hV W' hW f hf
  exact hf

@[ext] theorem ext {f g : CutMap V W} (e : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext e

variable (f : CutMap V W)

def map (X : V.Flag) : W.Flag :=
  X.zip X (fun x _ => f x) ⟨fun h _ => f.mono h, f.bot, f.top⟩

@[legal] theorem legal_map : Legal (@map G κ C κ₁ D) := by unfold map; legal

@[simp] theorem cut_map (X : V.Flag) (t) : (f.map X).cut t = f (X.cut t) := rfl

theorem map_mono : Monotone f.map := fun _ _ h t => f.mono (h t)

@[simp] theorem map_const (a ma) : f.map (V.const a ma) = W.const a ma := by
  ext1; simp; split <;> simp

@[simp] theorem map_zero : f.map 0 = 0 := f.map_const _ _

def id (V : C.Obj) : CutMap V V :=
  ⟨fun x => x,monotone_id,rfl,rfl,by legal⟩

@[simp] theorem id_apply (x : V.Sub) : id V x = x := rfl
@[simp] theorem id_map (X : V.Flag) : (id V).map X = X := rfl

def comp (g : CutMap W U) (f : CutMap V W) : CutMap V U :=
  ⟨fun x => g (f x), g.mono.comp f.mono, by simp, by simp, by legal⟩

@[legal] theorem legal_id : Legal (@id G κ C) := by unfold id; legal
@[legal] theorem legal_comp : Legal (@comp G κ C κ₁ D κ₂ E) := by unfold comp; legal

variable (g : CutMap W U)
@[simp] theorem comp_apply (x : V.Sub) : (g.comp f) x = g (f x) := rfl
@[simp] theorem comp_map (X : V.Flag) : (g.comp f).map X = g.map (f.map X) := rfl

end CutMap
namespace Obj.Flag
variable {X : V.Flag}

theorem On.map (hx : X.On s) (f : CutMap V W) : (f.map X).On s := hx.zip hx
theorem Within.map (hx : X.Within a b) (f : CutMap V W) : (f.map X).Within a b := hx.zip hx

def boxCuts (X : V.Flag) (f : V.Sub → W.Sub) (a b t : ℝˢ) : W.Sub :=
  if b < t then ⊥ else if t ≤ a then ⊤ else f (X.cut t)

@[legal] theorem legal_boxCuts : Legal (@boxCuts G κ C κ₁ D) := by unfold boxCuts; legal

theorem On.boxCuts (hx : X.On s) (ha : a ∈ s) (hb : b ∈ s)
    (f : V.Sub → W.Sub) (m : Monotone f) :
    Grained (X.boxCuts f a b) s := by
  unfold Flag.boxCuts
  constructor
  · intro t u h
    split
    · exact bot_le
    next nt =>
      rw [ite_eq_right (not_lt.mpr (h _ hb (not_lt.mp nt)))]
      split
      · rw [ite_eq_left (h _ ha ‹_›)]
      · split
        · exact le_top
        · exact m (hx.le h)
  · intro t h
    rw [ite_eq_right (not_lt.mpr (h _ hb)),ite_eq_left (h _ ha)]
  · intro t h
    rw [ite_eq_left (h _ hb)]

/-- Apply any monotone function to cuts, clipping to [a,b];
constant b when a > b. -/
def boxMap (X : V.Flag) (f : V.Sub → W.Sub) (a b : ℝˢ)
    (m : Monotone f) (l : Legal f := by legal)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) : W.Flag :=
  ⟨X.boxCuts f a b, by legal,
    let ⟨s,h⟩ := X.grain
    ⟨s ∪ (.single a ma ∪ .single b mb),
      (h.mono Grain.subset_union_left).boxCuts (by simp) (by simp) f m⟩⟩

theorem On.boxMap (hx : X.On s) (ha : a ∈ s) (hb : b ∈ s)
    {f : V.Sub → W.Sub} {m l ma mb} :
    (X.boxMap f a b m l ma mb).On s := hx.boxCuts ha hb f m

@[simp] theorem cut_boxMap {f : V.Sub → W.Sub} {m l ma mb t} :
    (X.boxMap f a b m l ma mb).cut t =
      if b < t then ⊥ else if t ≤ a then ⊤ else f (X.cut t) := rfl

theorem within_boxMap {f : V.Sub → W.Sub} {m l ma mb} (h : a ≤ b) :
    (X.boxMap f a b m l ma mb).Within a b where
  low k := by rw [cut_boxMap,ite_eq_right (not_lt.mpr (k.trans h)),ite_eq_left k]
  high k := by rw [cut_boxMap,ite_eq_left k]

@[legal] theorem legal_boxMap : Legal (@boxMap G κ C κ₁ D) := by
  legal_intro I v hv w hw x hx f hf y hy z hz m hm l hl my hmy mz hmz
  obtain ⟨r,_,h⟩ := grains hx.asLegal
  refine plot_of (fun i => r i ∪ (.single _ (my i) ∪ .single _ (mz i))) (fun i =>
    ((h i).mono Grain.subset_union_left).boxMap (by simp) (by simp)) ?_
  simp only [boxMap]
  legal

end Obj.Flag

namespace Obj.Sub

/-- Binary flag, score 1 on x, 0 on quotient. -/
def flag (x : V.Sub) :=
  (0 : V.Flag).boxMap (fun _ => x) 0 1 (fun _ _ _ => le_rfl)

@[legal] theorem legal_flag : Legal (@flag G κ C) := by unfold flag; legal

@[simp] theorem cut_flag (x : V.Sub) (t) :
    x.flag.cut t = if 1 < t then ⊥ else if t ≤ 0 then ⊤ else x := rfl

theorem flag_on (x : V.Sub) (h₀ : 0 ∈ s) (h₁ : 1 ∈ s) :
    x.flag.On s := (Flag.on_zero h₀).boxMap h₀ h₁

theorem flag_within (x : V.Sub) : x.flag.Within 0 1 := Flag.within_boxMap zero_le_one

@[simp] theorem flag_le_flag {x y : V.Sub} : x.flag ≤ y.flag ↔ x ≤ y := by
  constructor
  · intro h; simpa [show ¬ (1 : ℝˢ) ≤ 0 by trop] using h 1
  · intro h t; simp only [cut_flag]; split_ifs <;> first | rfl | assumption

@[simp] theorem flag_bot : (⊥ : V.Sub).flag = 0 := by
  ext1; simp only [cut_flag, Flag.cut_zero]; split
  · rw [ite_eq_right (by trop)]
  · rfl
@[simp] theorem flag_top : (⊤ : V.Sub).flag = V.const 1 := by
  ext1; simp [← not_le]

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
