module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Initial
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Sub
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Prod
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Transport

/-!
# Finite products of charts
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


theorem Arrow.congr {A : K.Chart F} {B : K.Chart G} {f f' g g'} (h : A.Arrow B f g)
    (cold : ∀ x, f x = (f' : F.obj ⟶ₒ G.obj) x)
    (hot : ∀ v x, (g v) x = (g' v : F.loc v ⟶ₜ G.loc v) x) : A.Arrow B f' g' := by
  obtain rfl := Obj.Hom.ext cold
  obtain rfl : g = g' := funext fun v => Tower.Hom.ext (hot v)
  exact h

variable {ι : Type} [Finite ι] {D : ι → K.Face} (A : ∀ i, K.Chart (D i))

local notation "C" => fun i => Skin.obj (Contour.skin (D i))
local notation "H" v:arg => fun i => Skin.loc (Contour.skin (D i)) v
local notation "L" v:arg => Lat.pi fun i => Contour.base (D i) v

section
variable [DecidableEq ι]

structure Block (s : Finset ι) where
  face : K.Face
  label : K.Chart face
  f : face.obj ⟶ₒ K.C.pi C
  g v : face.loc v ⟶ₜ Tower.pi (H v)
  u : K.C.pi C ⟶ₒ face.obj
  w v : Tower.pi (H v) ⟶ₜ face.loc v
  f_inj : Function.Injective f
  g_inj v : Function.Injective (g v)
  f_eq x {i} : i ∉ s → f x i = 0
  g_eq v x {i} : i ∉ s → g v x i = 0
  fu x {i} : i ∈ s → f (u x) i = x i
  gw v x {i} : i ∈ s → g v (w v x) i = x i
  sends v : (w v).Sends (L v) (face.base v)
  get i : label.Arrow (A i) ((Obj.eval C i).comp f)
    (fun v => (Tower.eval (H v) i).comp (g v))
  put i : (A i).Arrow label (u.comp (Obj.single C i))
    (fun v => (w v).comp (Tower.single (H v) i))

variable [K.Law]

theorem empty : Nonempty (Block A ∅) := by
  obtain ⟨F,⟨B⟩⟩ := K.has_chart
  exact ⟨{
    face := F.sub ⊥
    label := B.sub ⊥ (by rw [d_bot]; simp)
    f := 0, g := 0, u := 0, w := 0
    f_inj := by rintro x y _; exact Subtype.ext ((show x.1 = 0 from x.2).trans (Eq.symm y.2))
    g_inj v := by
      have eq (x : (F.red v ⊥).sub) : x.1 = 0 :=
        (B.red_bot v).le x.2
      intro x y _; exact Subtype.ext ((eq x).trans (eq y).symm)
    f_eq := by intros; rfl
    g_eq := by intros; rfl
    fu := by simp
    gw := by simp
    sends v _ _ := Lat.zero_mem _
    get _ := (Arrow.zero _ _).congr (fun _ => rfl) (fun _ _ => rfl)
    put _ := (Arrow.zero _ _).congr (fun _ => rfl) (fun _ _ => rfl)
  }⟩

variable {A}

theorem insert_block {s} (b : Block A s) (i) (hi : i ∉ s) :
    Nonempty (Block A (insert i s)) := by
  let f := b.f.comp (b.face.obj.fst (C i)) + (Obj.single C i).comp (b.face.obj.snd (C i))
  let g v := (b.g v).comp ((b.face.loc v).fst ((H v) i)) +
    (Tower.single (H v) i).comp ((b.face.loc v).snd ((H v) i))
  have fi x : f x i = x.2 := by
    change b.f x.1 i + Obj.single C i x.2 i = _
    rw [b.f_eq _ hi, Obj.single_apply_same,zero_add]
  have fj {j} (h : j ≠ i) x : f x j = b.f x.1 j := by
    change b.f x.1 j + Obj.single C i x.2 j = _
    rw [Obj.single_apply_of_ne h,add_zero]
  have gi v x : g v x i = x.2 := by
    change b.g v x.1 i + Tower.single (H v) i x.2 i = _
    rw [b.g_eq _ _ hi,Tower.single_apply_same,zero_add]
  have gj {j} (h : j ≠ i) v x : g v x j = b.g v x.1 j := by
    change b.g v x.1 j + Tower.single (H v) i x.2 j = _
    rw [Tower.single_apply_of_ne h,add_zero]
  refine ⟨{
    face := _
    label := (b.label.prod (A i)).label
    f := f, g := g
    u := b.u.prod (Obj.eval C i)
    w v := (b.w v).prod (Tower.eval (H v) i)
    f_inj := by
      intro x y e
      refine Prod.ext (b.f_inj (funext fun j => ?_)) (by rw [← fi,← fi,e])
      by_cases h : j = i
      · subst j; rw [b.f_eq _ hi,b.f_eq _ hi]
      · rw [← fj h,← fj h,e]
    g_inj v := by
      intro x y e
      refine Prod.ext (b.g_inj v (funext fun j => ?_)) (by rw [← gi,← gi,e])
      by_cases h : j = i
      · subst j; rw [b.g_eq _ _ hi,b.g_eq _ _ hi]
      · rw [← gj h,← gj h,e]
    f_eq := by
      intro x j h
      simp only [Finset.mem_insert,not_or] at h
      exact (fj h.1 x).trans (b.f_eq _ h.2)
    g_eq := by
      intro v x j h
      simp only [Finset.mem_insert,not_or] at h
      exact (gj h.1 v x).trans (b.g_eq _ _ h.2)
    fu := by
      intro x j h
      by_cases e : j = i
      · subst j; exact fi _
      · rw [fj e]
        exact b.fu x ((Finset.mem_insert.mp h).resolve_left e)
    gw := by
      intro v x j h
      by_cases e : j = i
      · subst j; exact gi _ _
      · rw [gj e]
        exact b.gw v x ((Finset.mem_insert.mp h).resolve_left e)
    sends v _ hx := ⟨b.sends v hx,hx i trivial⟩
    get := ?_
    put := ?_
  }⟩
  · intro j
    by_cases h : j = i
    · subst j
      exact (b.label.snd (A i)).congr (fun x => (fi x).symm) (fun v x => (gi v x).symm)
    exact ((b.get j).comp (b.label.fst (A i))).congr
      (fun x => (fj h x).symm) (fun v x => (gj h v x).symm)
  · intro j
    have p := (b.label.inl (A i)).comp (b.put j)
    by_cases h : i = j
    · subst j
      exact (p.add (b.label.inr (A i))).congr
        (fun x => Prod.ext (add_zero _) ((zero_add x).trans (Obj.single_apply_same (A := C) i x).symm))
        (fun v x => Prod.ext (add_zero _) ((zero_add x).trans (Tower.single_apply_same (A := H v) i x).symm))
    exact p.congr (fun x => Prod.ext rfl (Obj.single_apply_of_ne (A := C) h x).symm)
      (fun v x => Prod.ext rfl (Tower.single_apply_of_ne (A := H v) h x).symm)

variable (A)

theorem block (s) : Nonempty (Block A s) := by
  induction s using Finset.induction_on with
  | empty => exact empty A
  | insert _ _ hi ih => exact insert_block ih.some _ hi

end

variable [K.Law]

theorem pi_exists : ∃ z : Ink K.Chart (K.C.pi C) (fun v => Tower.pi (H v)) (fun v => L v),
    (∀ i, z.label.Arrow (A i) (Obj.eval C i) (fun v => Tower.eval (H v) i)) ∧
    (∀ [DecidableEq ι] i, (A i).Arrow z.label (Obj.single C i) (fun v => Tower.single (H v) i)) := by
  classical
  let := Fintype.ofFinite ι
  let de : DecidableEq ι := Classical.typeDecidableEq _
  obtain ⟨b⟩ := block A Finset.univ
  have fu x : b.f (b.u x) = x := funext fun i => b.fu x (Finset.mem_univ i)
  have gw v x : b.g v (b.w v x) = x := funext fun i => b.gw v x (Finset.mem_univ i)
  have wg v x : b.w v (b.g v x) = x := b.g_inj v (gw ..)
  let e : b.face.obj ≅ₒ K.C.pi C := ⟨b.f,b.f_inj,fun x => ⟨_,fu x⟩⟩
  let j v : b.face.loc v ≅ₜ Tower.pi (H v) := ⟨b.g v,b.w v,wg v,gw v⟩
  have bases v x : b.g v x ∈ L v ↔ x ∈ b.face.base v := by
    constructor
    · intro h; rw [← wg v x]; exact b.sends v h
    · exact fun h => Lat.mem_pi.mpr fun i => (b.get i).sends v h
  obtain ⟨z,h,k⟩ := b.label.shift e j bases
  refine ⟨z,fun i => ((b.get i).comp k).congr
    (fun x => congrFun (e.apply_symm_apply x) i)
    (fun v x => congrFun (gw v x) i),?_⟩
  intro d i
  obtain rfl : de = d := Subsingleton.elim _ _
  exact (h.comp (b.put i)).congr (fun _ => fu _) (fun v _ => gw v _)

@[implicit_reducible]
def pi : Ink K.Chart (K.C.pi C) (fun v => Tower.pi (H v)) (fun v => L v) :=
  (pi_exists A).choose

theorem eval (i) : (pi A).label.Arrow (A i) (Obj.eval C i) (fun v => Tower.eval (H v) i) :=
  (pi_exists A).choose_spec.1 i

theorem single [DecidableEq ι] (i) :
    (A i).Arrow (pi A).label (Obj.single C i) (fun v => Tower.single (H v) i) :=
  (pi_exists A).choose_spec.2 i

end Chart
end Kit
end WC
end OAI.NumberTheory.ShaFiniteness
