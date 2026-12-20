module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lat

/-! Finite products. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable {ι : Type} [Finite ι]

@[implicit_reducible]
def pi (A : ι → Tower M) : Tower M where
  α := ∀ i, A i
  suf a := AddSubgroup.pi Set.univ fun i => (A i).suf a
  run s := ⟨⟨fun x i => (A i).run s (x i), funext fun i => map_zero _⟩,
    fun x y => funext fun i => map_add _ (x i) (y i)⟩
  anti _ _ h _ hx i hi := (A i).anti h (hx i hi)
  cover x := by
    have ev (i) : ∀ᶠ a in atBot, x i ∈ (A i).suf a :=
      let ⟨a,h⟩ := (A i).cover (x i)
      (eventually_le_atBot a).mono fun _ he => (A i).anti he h
    obtain ⟨a,h⟩ := (eventually_all.mpr ev).exists
    exact ⟨a,fun i _ => h i⟩
  sep _ h := funext fun i => (A i).sep _ fun a => h a i trivial
  complete x h := by
    choose y hy using fun i =>
      (A i).complete (fun n => x n i) (fun n => h n i trivial)
    exact ⟨y,fun n i _ => hy i n⟩
  run_zero x := funext fun i => (A i).run_zero (x i)
  run_add s t x := funext fun i => (A i).run_add s t (x i)
  run_mem s := fun h i hi => (A i).run_mem s (h i hi)
  bar a b := H.pi fun i => (A i).bar a b

  see a b :=
    let G := AddSubgroup.pi Set.univ fun i => (A i).suf a
    let f (i) : G →+ (A i).suf a :=
      ⟨⟨fun x => ⟨x.val i,x.property i trivial⟩,rfl⟩, fun _ _ => rfl⟩
    let g (i) := ((A i).see a b).comp (f i)
    ⟨⟨fun x i => g i x, funext fun i => map_zero (g i)⟩,
     fun x y => funext fun i => map_add (g i) x y⟩
  surj a b := by
    intro z
    choose x h using fun i => (A i).surj a b (z i)
    exact ⟨⟨fun i => x i,fun i _ => (x i).property⟩, funext h⟩
  see_eq_zero {a b} x := by
    let h (i) := (A i).see_eq_zero (b := b) (a := a) ⟨_,x.property i trivial⟩
    exact ⟨fun e i _ => (h i).mp (congrFun e i),
      fun e => funext fun i => (h i).mpr (e i trivial)⟩
  trim_ex ha hb :=
    ⟨Obj.Hom.piMap fun i => (A i).trim ha hb,
     fun x => funext fun i => (A i).trim_see ha hb ⟨_,x.property i trivial⟩⟩
  slide_ex s a b :=
    ⟨fun z i => (A i).slide s a b (z i),
     Motion.Semi.pi (fun i => ((A i).semi_slide s a b).pre (Obj.eval _ i).isHom),
     fun x => funext fun i => (A i).slide_see s ⟨_,x.property i trivial⟩⟩


def eval (A : ι → Tower M) (i : ι) : pi A ⟶ₜ A i :=
  ⟨⟨⟨fun x => x i,rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, Safe.aligned fun _ _ =>
    ⟨Obj.eval _ i, fun x => ⟨x.property i trivial,rfl⟩⟩⟩

variable {A : ι → Tower M}

@[simp] theorem eval_apply (i : ι) (x : pi A) : eval A i x = x i := rfl
@[simp] theorem roll_pi (s) (x : pi A) (i) :
    (pi A).roll s x i = (A i).roll s (x i) := rfl

def Hom.pi (f : ∀ i, T ⟶ₜ A i) : T ⟶ₜ Tower.pi A where
  toAdd := ⟨⟨fun x i => f i x, funext fun i => map_zero (f i)⟩,
    fun x y => funext fun i => map_add (f i) x y⟩
  rolls s x := funext fun i => (f i).rolls s x
  safe := fun a => by
    filter_upwards [eventually_all.mpr fun i => (f i).safe a] with c hc d
    filter_upwards [eventually_all.mpr fun i => hc i d] with b hb
    choose g hg using hb
    refine ⟨Obj.Hom.pi g, fun x => ?_⟩
    choose k hk using fun i => hg i x
    exact ⟨fun i _ => k i, funext hk⟩

@[simp] theorem Hom.pi_apply (f : ∀ i, T ⟶ₜ A i) (x : T) (i : ι) :
    Hom.pi f x i = f i x := rfl

def Hom.piMap {B : ι → Tower M} (f : ∀ i, A i ⟶ₜ B i) :
    Tower.pi A ⟶ₜ Tower.pi B :=
  Hom.pi fun i => (f i).comp (eval A i)

@[simp] theorem Hom.piMap_apply {B : ι → Tower M} (f : ∀ i, A i ⟶ₜ B i)
    (x : Tower.pi A) (i : ι) : Hom.piMap f x i = f i (x i) := rfl

section
variable [DecidableEq ι]

def single (A : ι → Tower M) (i : ι) : A i ⟶ₜ pi A :=
  Hom.pi (Pi.single (M := fun j => A i ⟶ₜ A j) i (A i).id)

@[simp] theorem single_apply_same (i : ι) (x : A i) :
    single A i x i = x := by simp [single]

@[simp] theorem single_apply_of_ne {i j : ι} (h : j ≠ i) (x : A i) :
    single A i x j = 0 := by simp [single,h]

end

theorem Adm.pi {P : ∀ i, A i → Prop} (h : ∀ i, (A i).Adm (P i)) :
    (Tower.pi A).Adm (fun x => ∀ i, P i (x i)) := by
  intro a b
  refine ⟨Cut.pi fun i => (h i).trace a b, fun z => ?_⟩
  rw [Cut.mem_pi]
  simp only [mem_trace]
  constructor
  · intro hz
    choose x hx e using hz
    exact ⟨⟨fun i => x i, fun i _ => (x i).property⟩, hx, funext e⟩
  · rintro ⟨x,hx,rfl⟩ i
    exact ⟨⟨_,x.property i trivial⟩, hx i,rfl⟩


def Lat.pi (U : ∀ i, (A i).Lat) : (Tower.pi A).Lat where
  sg := AddSubgroup.pi Set.univ fun i => (U i).sg
  adm := (Adm.pi fun i => (U i).adm).congr fun _ =>
    ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rolls s := fun _ h i hi => (U i).rolls s (h i hi)
  lower := let ⟨a,h⟩ := (eventually_all.mpr fun i => (U i).lower_ev).exists
           ⟨a,fun _ k i hi => h i (k i hi)⟩
  upper := let ⟨a,h⟩ := (eventually_all.mpr fun i => (U i).upper_ev).exists
           ⟨a,fun _ k i hi => h i (k i hi)⟩

@[simp] theorem Lat.mem_pi {U : ∀ i, (A i).Lat} {x} :
    x ∈ Lat.pi U ↔ ∀ i, x i ∈ U i :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

def Sub.pi (U : ∀ i, (A i).Sub) : (Tower.pi A).Sub where
  sg := AddSubgroup.pi Set.univ fun i => (U i).sg
  adm := (Adm.pi fun i => (U i).adm).congr fun _ =>
    ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rolls s := fun _ h i hi => (U i).rolls s (h i hi)
  closed x h := fun i hi => (U i).closed (x i) fun a =>
    let ⟨y,hy,e⟩ := h a
    ⟨y i, hy i hi, e i hi⟩

@[simp] theorem Sub.mem_pi {U : ∀ i, (A i).Sub} {x} :
    x ∈ Sub.pi U ↔ ∀ i, x i ∈ U i :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

end OAI.NumberTheory.ShaFiniteness.Tower
