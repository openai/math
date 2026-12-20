/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Basic

/-!
# kx.Wire elements (pins) and products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

attribute [simp] act_id act_comp act_add act_add_map

@[simp] theorem act_zero (f : kx.Arr A B) : C.act (s := s) f 0 = 0 := by
  simpa using C.act_add f (0 : C.Pin s A) 0

@[simp] theorem act_zero_map (x : C.Pin s A) : C.act (0 : kx.Arr A B) x = 0 := by
  simpa using C.act_add_map (0 : kx.Arr A B) 0 x

@[simp] theorem act_neg (f : kx.Arr A B) (x : C.Pin s A) : C.act f (-x) = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← act_add, neg_add_cancel, act_zero])

@[simp] theorem act_neg_map (f : kx.Arr A B) (x : C.Pin s A) : C.act (-f) x = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← act_add_map, neg_add_cancel, act_zero_map])

@[simp] theorem act_sub (f : kx.Arr A B) (x y : C.Pin s A) :
    C.act f (x-y) = C.act f x - C.act f y := by simp [sub_eq_add_neg]

@[simp] theorem act_sub_map (f g : kx.Arr A B) (x : C.Pin s A) :
    C.act (f-g) x = C.act f x - C.act g x := by simp [sub_eq_add_neg]

@[legal] theorem legal_neg : Legal (fun A (x : C.Pin s A) => -x) := by
  simpa using show Legal (fun A (x : C.Pin s A) => C.act (-Knobs.id A) x) from by legal

@[legal] theorem legal_sub : Legal (fun A (x y : C.Pin s A) => x-y) := by
  simp only [sub_eq_add_neg]; legal

namespace Pin

def fst (z : C.Pin s (Knobs.prod A B)) : C.Pin s A := C.act (Knobs.fst ..) z
def snd (z : C.Pin s (Knobs.prod A B)) : C.Pin s B := C.act (Knobs.snd ..) z
def pair (x : C.Pin s A) (y : C.Pin s B) : C.Pin s (Knobs.prod A B) :=
  C.act (Knobs.inl ..) x + C.act (Knobs.inr ..) y

@[legal] theorem legal_fst : Legal (@fst G kx C s) := by unfold fst; legal
@[legal] theorem legal_snd : Legal (@snd G kx C s) := by unfold snd; legal
@[legal] theorem legal_pair : Legal (@pair G kx C s) := by unfold pair; legal

variable (x : C.Pin s A) (y : C.Pin s B) (z : C.Pin s (Knobs.prod A B))

@[simp] theorem fst_pair : (x.pair y).fst = x := by
  unfold pair fst
  rw [act_add, ← act_comp, ← act_comp]
  have h : (Knobs.fst A B).comp (Knobs.inl ..) = Knobs.id A := Knobs.Coherent.fst_inl _ _
  have g : (Knobs.fst A B).comp (Knobs.inr ..) = 0 := Knobs.Coherent.fst_inr _ _
  rw [h, g]; simp

@[simp] theorem snd_pair : (x.pair y).snd = y := by
  unfold pair snd
  rw [act_add, ← act_comp, ← act_comp]
  have h : (Knobs.snd A B).comp (Knobs.inl ..) = 0 := Knobs.Coherent.snd_inl _ _
  have g : (Knobs.snd A B).comp (Knobs.inr ..) = Knobs.id B := Knobs.Coherent.snd_inr _ _
  rw [h, g]; simp

@[simp] theorem eta : z.fst.pair z.snd = z := by
  unfold pair fst snd
  rw [← act_comp, ← act_comp, ← act_add_map]
  suffices (Knobs.inl A B).comp (Knobs.fst ..) + (Knobs.inr A B).comp (Knobs.snd ..) =
      Knobs.id _ from by rw [this, act_id]
  exact Knobs.Coherent.sum_id A B

@[ext] theorem ext {z z' : C.Pin s (Knobs.prod A B)} (h : z.fst = z'.fst) (g : z.snd = z'.snd) :
    z = z' := by
  rw [← z.eta,h,g,eta]

@[simp] theorem pair_inj {x x' : C.Pin s A} {y y' : C.Pin s B} :
    x.pair y = x'.pair y' ↔ x = x' ∧ y = y' := by
  rw [Pin.ext_iff]; simp


variable (z' : C.Pin s (Knobs.prod A B))

@[simp] theorem fst_zero : (0 : C.Pin s (Knobs.prod A B)).fst = 0 := act_zero _
@[simp] theorem fst_add : (z+z').fst = z.fst + z'.fst := C.act_add _ _ _
@[simp] theorem fst_neg : (-z).fst = -z.fst := act_neg _ _
@[simp] theorem fst_sub : (z-z').fst = z.fst - z'.fst := act_sub _ _ _

@[simp] theorem snd_zero : (0 : C.Pin s (Knobs.prod A B)).snd = 0 := act_zero _
@[simp] theorem snd_add : (z+z').snd = z.snd + z'.snd := C.act_add _ _ _
@[simp] theorem snd_neg : (-z).snd = -z.snd := act_neg _ _
@[simp] theorem snd_sub : (z-z').snd = z.snd - z'.snd := act_sub _ _ _

@[simp] theorem pair_zero : (0 : C.Pin s A).pair (0 : C.Pin s B) = 0 := by ext <;> simp

@[simp] theorem pair_eq_zero : x.pair y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [Pin.ext_iff]; simp

theorem exists_pair {p : C.Pin s (Knobs.prod A B) → Prop} :
    (∃ z, p z) ↔ ∃ x y, p (pair x y) :=
  ⟨fun ⟨z,h⟩ => ⟨z.fst,z.snd,by simpa⟩, fun ⟨_,_,h⟩ => ⟨_,h⟩⟩

theorem forall_pair {p : C.Pin s (Knobs.prod A B) → Prop} :
    (∀ z, p z) ↔ ∀ x y, p (pair x y) :=
  ⟨fun h _ _ => h _,fun h z => by simpa using h z.fst z.snd⟩

end Pin

@[simp] theorem act_fst (z : C.Pin s (Knobs.prod A B)) :
    C.act (Knobs.fst ..) z = z.fst := rfl

@[simp] theorem act_snd (z : C.Pin s (Knobs.prod A B)) :
    C.act (Knobs.snd ..) z = z.snd := rfl

@[simp] theorem act_pair (f : kx.Arr D A) (g : kx.Arr D B) (x : C.Pin s D) :
    C.act (f.pair g) x = (C.act f x).pair (C.act g x) := by
  have h : (Knobs.fst ..).comp (f.pair g) = f := Knobs.Coherent.fst_pair _ _
  have k : (Knobs.snd ..).comp (f.pair g) = g := Knobs.Coherent.snd_pair _ _
  ext
  · rw [Pin.fst_pair, ← act_fst, ← act_comp,h]
  · rw [Pin.snd_pair, ← act_snd, ← act_comp,k]

@[simp] theorem act_prod {E : kx.Wire} (f : kx.Arr A B) (g : kx.Arr D E) (z : C.Pin s (Knobs.prod A D)) :
    C.act (f.prod g) z = (C.act f z.fst).pair (C.act g z.snd) := by
  simp [Knobs.Arr.prod]

@[simp] theorem act_swap (z : C.Pin s (Knobs.prod A B)) :
    C.act (Knobs.swap ..) z = z.snd.pair z.fst := by
  have : Knobs.swap A B = (Knobs.snd _ _).pair (Knobs.fst _ _) := rfl
  simp [this]

@[simp] theorem act_inl (x : C.Pin s A) :
    C.act (Knobs.inl A B) x = x.pair 0 := by
  simp [Pin.pair]

@[simp] theorem act_inr (y : C.Pin s B) :
    C.act (Knobs.inr A B) y = Pin.pair 0 y := by
  simp [Pin.pair]

@[simp] theorem act_wireAdd (z : C.Pin s (Knobs.prod A A)) :
    C.act (Knobs.add A) z = z.fst + z.snd := by simp [Knobs.add]

@[simp] theorem act_wireSub (z : C.Pin s (Knobs.prod A A)) :
    C.act (Knobs.sub A) z = z.fst - z.snd := by simp [Knobs.sub]

end OAI.NumberTheory.RankCircuits.HX
