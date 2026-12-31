module

public import OAI.NumberTheory.Langlands.Stalks.TensorBasic
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Abelian categories of germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stalks

open CategoryTheory.Langlands

open scoped Ac
open Filter

variable {I : Type} {l : Filter I} {C D : I → Ac.{0}}


variable [∀ i, Abel (C i)]
variable {X Y Z : Cat l C}
variable {f : ∀ i, Mor (X i) (Y i)} {g : ∀ i, Mor (Y i) (Z i)}

namespace Model

set_option backward.isDefEq.respectTransparency.types false in
def model : ModelA (Cat l C) where
  El X := G l fun i => El (X i)
  act f := {
    toFun := G.op₂ (fun _ => Mor.act) f
    map_zero' := by cases f using morElim; exact G.all fun _ => Mor.map_zero _
    map_add' := by
      cases f using morElim; intro x y; cases x; cases y
      exact G.all fun _ => Mor.map_add ..
  }
  act_aid x := by cases x; exact G.all fun _ => Mor.aid_apply _
  act_seq f g x := by
    cases f using morElim; cases g using morElim; cases x
    exact G.all fun _ => Mor.seq_apply ..
  act_add f g x := by
    cases f using morElim; cases g using morElim; cases x
    exact G.all fun _ => Mor.add_apply ..

theorem mono : Function.Injective (model.act (mk (X := X) f)) ↔ ∀ᶠ i in l, (f i).Monic := by
  constructor
  · intro h
    have k : ∀ᶠ i in l, ∀ p : El (X i) × El (X i), f i p.1 = f i p.2 → p.1 = p.2 := by
      refine ae_all_guarded (fun _ => (0,0)) (fun _ => rfl) fun p hp => ?_
      exact G.eq.mp <| @h (G.mk fun i => (p i).1) (G.mk fun i => (p i).2) (G.eq.mpr hp)
    exact k.mono fun _ hi a b => hi (a,b)

  · intro h x y e
    cases x using G.elim; cases y using G.elim
    exact G.eq.mpr <| (h.and (G.eq.mp e)).mono fun _ a => a.1 a.2

theorem im {y : ∀ i, El (Y i)} :
    (∃ x, model.act (mk (X := X) f) x = G.mk y) ↔ ∀ᶠ i in l, ∃ x, f i x = y i := by
  constructor
  · rintro ⟨x,h⟩
    cases x using G.elim
    exact (G.eq.mp h).mono fun _ a => ⟨_,a⟩
  · intro h
    obtain ⟨x,h⟩ := exists_ae (fun _ => 0) h
    exact ⟨G.mk x,G.eq.mpr h⟩

theorem epi : Function.Surjective (model.act (mk (X := X) f)) ↔ ∀ᶠ i in l, (f i).Epic := by
  constructor
  · intro h
    exact ae_all (fun _ => 0) fun y => im.mp (h (G.mk y))
  · intro h y
    induction y using G.elim with | mk y =>
      exact im.mpr (h.mono fun i a => a (y i))

theorem exact :
    (∀ y, model.act (mk (X := Y) g) y = 0 ↔ ∃ x, model.act (mk f) x = y) ↔
    ∀ᶠ i in l, ExactA (f i) (g i) := by
  constructor
  · intro h
    have h₁ : ∀ᶠ i in l, ∀ y, g i y = 0 → ∃ x, f i x = y :=
      ae_all_guarded (fun _ => 0) (fun i => (g i).map_zero) fun y hy =>
        im.mp ((h (G.mk y)).mp (G.eq.mpr hy))

    have h₂ : ∀ᶠ i in l, ∀ y, (∃ x, f i x = y) → g i y = 0 :=
      ae_all_guarded (fun _ => 0) (fun i => ⟨0,(f i).map_zero⟩) fun y hy =>
        G.eq.mp ((h (G.mk y)).mpr (im.mpr hy))
    exact (h₁.and h₂).mono fun _ a y => ⟨a.1 y, a.2 y⟩
  · intro h y
    induction y using G.elim with | mk y =>
      rw [im]
      exact G.eq.trans (eventually_congr <| h.mono fun i a => a (y i))

theorem good : (model (l := l) (C := C)).Good where
  faithful f g h := by
    cases f using morElim; cases g using morElim
    rename_i f g
    have : ∀ᶠ i in l, ∀ x, f i x = g i x :=
      ae_all (fun _ => 0) fun x => G.eq.mp (h (G.mk x))
    exact G.eq.mpr (this.mono fun _ => Mor.ext)
  hasKer f := by
    cases f using morElim; rename_i f
    choose K g h using fun i => Abel.good.hasKer (f i)
    exact ⟨K, mk g, mono.mpr (.of_forall fun i => (h i).1),
      exact.mpr (.of_forall fun i => (h i).2)⟩
  hasCoker f := by
    cases f using morElim; rename_i f
    choose K g h using fun i => Abel.good.hasCoker (f i)
    exact ⟨K, mk g, epi.mpr (.of_forall fun i => (h i).1),
      exact.mpr (.of_forall fun i => (h i).2)⟩
  reflects f h := by
    cases f using morElim
    exact isIso_mk.mpr (((mono.mp h.1).and (epi.mp h.2)).mono fun _ => Abel.good.reflects _)

end Model

instance : Abel (Cat l C) := ⟨Model.model, Model.good⟩

theorem monic_mk : (mk (X := X) f).Monic ↔ ∀ᶠ i in l, (f i).Monic := Model.mono
theorem epic_mk : (mk (X := X) f).Epic ↔ ∀ᶠ i in l, (f i).Epic := Model.epi

theorem exact_mk : ExactA (mk (X := X) f) (mk g) ↔ ∀ᶠ i in l, ExactA (f i) (g i) :=
  Model.exact

theorem short_mk : ShortExactA (mk (X := X) f) (mk g) ↔ ∀ᶠ i in l, ShortExactA (f i) (g i) := by
  constructor
  · intro h
    filter_upwards [monic_mk.mp h.monic, exact_mk.mp h.exact, epic_mk.mp h.epic]
    exact fun _ => ShortExactA.mk
  · intro h
    exact ⟨monic_mk.mpr (h.mono fun _ => ShortExactA.monic),
      exact_mk.mpr (h.mono fun _ => ShortExactA.exact),
      epic_mk.mpr (h.mono fun _ => ShortExactA.epic)⟩

section
variable [∀ i, Tensor (C i)]

theorem exact_point {A : Ac.{0}} [Tensor A] [Abel A]
    {F : ∀ i, TFun A (C i)} (h : ∀ i, (F i).Exact) : (point (l := l) F).Exact := by
  intro X Y Z f g e
  exact short_mk.mpr (.of_forall fun i => h i e)

theorem exact_map [∀ i, Tensor (D i)] [∀ i, Abel (D i)]
    {F : ∀ i, TFun (C i) (D i)} (h : ∀ i, (F i).Exact) :
    (map (l := l) F).Exact := by

  intro X Y Z f g e
  cases f using morElim; cases g using morElim
  exact short_mk.mpr <| (short_mk.mp e).mono fun i a => h i a
instance [∀ i, TensorExact (C i)] : TensorExact (Cat l C) where
  tLeft_exact W := by
    intro X Y Z f g h
    cases f using morElim; cases g using morElim
    exact short_mk.mpr <| (short_mk.mp h).mono fun i a => tLeft_exact (W i) a
  tRight_exact W := by
    intro X Y Z f g h
    cases f using morElim; cases g using morElim
    exact short_mk.mpr <| (short_mk.mp h).mono fun i a => tRight_exact (W i) a

instance [∀ i, TensorRightExact (C i)] : TensorRightExact (Cat l C) where
  tLeft_rightExact W := by
    intro X Y Z f g h e
    cases f using morElim; cases g using morElim
    have k := ((exact_mk.mp h).and (epic_mk.mp e)).mono fun i a =>
      tLeft_rightExact (W i) a.1 a.2
    exact ⟨exact_mk.mpr (eventually_and.1 k).1, epic_mk.mpr (eventually_and.1 k).2⟩
  tRight_rightExact W := by
    intro X Y Z f g h e
    cases f using morElim; cases g using morElim
    have k := ((exact_mk.mp h).and (epic_mk.mp e)).mono fun i a =>
      tRight_rightExact (W i) a.1 a.2
    exact ⟨exact_mk.mpr (eventually_and.1 k).1, epic_mk.mpr (eventually_and.1 k).2⟩
end

def cut (s : ∀ i, Sb (X i)) : Sb X :=
  let Y : Cat l C := fun i => (s i).obj
  (mk (X := Y) fun i => (s i).incl).range

variable {s t : ∀ i, Sb (X i)}

theorem mem_cut (x : ∀ i, El (X i)) :
    (G.mk x : El X) ∈ cut s ↔ ∀ᶠ i in l, x i ∈ s i :=
  Model.im.trans <| eventually_congr (.of_forall fun _ => (Sb.mem_iff ..).symm)

theorem le_cut : cut (X := X) s ≤ cut t ↔ ∀ᶠ i in l, s i ≤ t i := by
  constructor
  · intro h
    change ∀ᶠ i in l, ∀ x, x ∈ s i → x ∈ t i
    exact ae_all_guarded (fun _ => 0) (fun i => (s i).zero_mem) fun x hx =>
      (mem_cut x).mp (h ((mem_cut x).mpr hx))
  · intro h x
    induction x using G.elim with | mk x =>
      erw [mem_cut, mem_cut]
      exact fun k => (h.and k).mono fun _ a => a.1 a.2

theorem eq_cut : cut (X := X) s = cut t ↔ ∀ᶠ i in l, s i = t i := by
  simp_rw [le_antisymm_iff, le_cut, eventually_and]

theorem range_mk :
    (mk (X := X) f).range = cut fun i => (f i).range := by
  apply Sb.ext
  intro x
  induction x using G.elim with | mk x =>
    erw [mem_cut]
    exact Model.im

theorem cut_surjective : Function.Surjective (cut (X := X)) :=
  fun p => ⟨fun i => (rep p.incl i).range, by rw [← range_mk, mk_rep, Sb.range_incl]⟩

theorem inf_cut : cut (X := X) s ⊓ cut t = cut fun i => s i ⊓ t i := by
  apply Sb.ext
  intro x
  induction x using G.elim with | mk x =>
    erw [Sb.mem_inf, mem_cut, mem_cut, mem_cut]
    exact eventually_and.symm

theorem sup_cut : cut (X := X) s ⊔ cut t = cut fun i => s i ⊔ t i := by
  apply eq_of_forall_ge_iff
  intro p
  obtain ⟨q,rfl⟩ := cut_surjective p
  simp_rw [sup_le_iff, le_cut, sup_le_iff, eventually_and]

theorem graph_mk :
    (mk (X := X) f).graph = cut fun i => (f i).graph := by
  apply Sb.ext
  intro x
  induction x using G.elim with | mk x =>
    erw [mem_cut]
    exact G.eq

variable [∀ i, Tensor (C i)] [∀ i, Abel (D i)] [∀ i, Tensor (D i)]

theorem map_cut {F : ∀ i, TFun (C i) (D i)} (h : ∀ i, (F i).Exact) :
    (map F).sub (cut (X := X) s) = cut fun i => (F i).sub (s i) := by
  dsimp only [cut]
  erw [(exact_map h).sub_range]
  exact range_mk

end OAI.NumberTheory.Langlands.Stalks
