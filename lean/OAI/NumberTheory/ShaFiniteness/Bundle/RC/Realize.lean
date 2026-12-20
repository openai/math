module
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Cold

import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Presentation

/-!
# Stage of HX objects at standard-part precision

Only admit objects of bounded dimension. Read length by standard part.
Use HX maps as generating wires for this Stage. We don't claim that every
Stage map lifts to an HX map.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ}
variable {X Y : C.Obj}

public theorem le_here (U V : X.Sub) : U ⊆[here] V ↔ U.leak V ≺ 1 := by
  rw [Obj.Sub.leAt_iff_vanish]
  simp [here, Obs.Vanish]
  rtrop

namespace Realize

@[expose] public def sg (U : X.Sub) : AddSubgroup (X.El here) where
  carrier := {x | x ∈ₕ U}
  zero_mem' := U.zero_mem
  add_mem' := U.add_mem
  neg_mem' := U.neg_mem

def arrow (f : X ⟶ₕ Y) : X.El here →+ Y.El here where
  toFun := f.apply
  map_zero' := by simp
  map_add' := f.apply_add

@[simp] public theorem mem_sg (u : X.El here) (U) : u ∈ sg U ↔ u ∈ₕ U := Iff.rfl

@[simp] theorem arrow_apply (f : X ⟶ₕ Y) (u) : arrow f u = f u := rfl

theorem sg_bot : sg (⊥ : X.Sub) = ⊥ := by ext; simp

theorem sg_inf (U V : X.Sub) : sg (U ⊓ V) = sg U ⊓ sg V := by ext; simp

theorem sg_sup (U V : X.Sub) : sg (U ⊔ V) = sg U ⊔ sg V := by
  ext; simp [AddSubgroup.mem_sup, hx_mem]

theorem sg_image (f : X ⟶ₕ Y) (U) : sg (f.image U) = (sg U).map (arrow f) := by
  ext; simp [hx_mem]

theorem sg_ker (f : X ⟶ₕ Y) : sg f.ker = (arrow f).ker := by ext; simp

structure Tag (C : HX G κ) : Type 2 where
  X : C.Obj
  bound : X.dim ≼ 1

abbrev carrier (i : Tag C) := i.X.El here

def wt (i : Tag C) (A : AddSubgroup (carrier i)) : ℝ :=
  sts (Function.invFun sg A).dim

def wire (i j : Tag C) : AddSubgroup (carrier i →+ carrier j) where
  carrier := Set.range arrow
  zero_mem' := ⟨0, by ext; simp⟩
  add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f+g, by ext; simp⟩
  neg_mem' := by rintro _ ⟨f, rfl⟩; exact ⟨-f, by ext; simp⟩

theorem finite (i : Tag C) (U : i.X.Sub) : U.dim ≼ 1 := by
  trop [U.dim_le, U.dim_nonneg, i.bound]

theorem dim_le {U V : X.Sub} (h : sg U ≤ sg V) : U.dim ≤ₐ[2] V.dim := by
  have h := (le_here U V).mp h
  unfold Obj.Sub.leak at h
  trop [Obj.Sub.dim_mono (inf_le_right (a := U) (b := V))]

theorem st (i : Tag C) (U : i.X.Sub) : HasSt U.dim (wt i (sg U)) := by
  have e : sg (Function.invFun sg (sg U)) = sg U := Function.invFun_eq ⟨U, rfl⟩
  have h : HasSt (Function.invFun sg (sg U)).dim (wt i (sg U)) := has_sts (finite i _)
  trop [dim_le e.le, dim_le e.ge]

variable [Nonempty C.Obj]

def present (C : HX G κ) [Nonempty C.Obj] :
    Stage.Presentation (carrier (C := C)) where
  adm _ A := A ∈ Set.range sg
  wt := wt
  wire := wire
  id _ := ⟨Hom.id _, by ext; simp⟩
  comp := by rintro _ _ _ _ _ ⟨g, rfl⟩ ⟨f, rfl⟩; exact ⟨g.comp f, by ext; simp⟩
  adm_bot _ := ⟨⊥, sg_bot⟩
  adm_top _ := ⟨⊤, by ext; simp⟩
  adm_inf := by rintro _ _ _ ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨_, sg_inf U V⟩
  adm_sup := by rintro _ _ _ ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨_, sg_sup U V⟩
  wt_bot i := by
    rw [← sg_bot]
    exact (st i ⊥).unique (by rw [Obj.Sub.dim_bot]; exact HasSt.zero)
  wt_mono := by
    rintro i _ _ ⟨U, rfl⟩ ⟨V, rfl⟩ h
    exact ((st i U).le (st i V)).mpr (dim_le h)
  wt_val := by
    rintro i _ _ ⟨U, rfl⟩ ⟨V, rfl⟩
    rw [← sg_inf, ← sg_sup]
    exact ((st i (U ⊓ V)).add (st i (U ⊔ V))).unique
      (by rw [U.dim_inf_add_sup]; exact (st i U).add (st i V))
  adm_map := by rintro _ _ _ _ ⟨f, rfl⟩ ⟨U, rfl⟩; exact ⟨_, sg_image f U⟩
  adm_comap := by
    rintro _ _ _ _ ⟨f, rfl⟩ ⟨V, rfl⟩
    exact ⟨f.preimage V, by ext; simp⟩
  wt_map := by
    rintro i j _ _ ⟨f, rfl⟩ ⟨U, rfl⟩
    rw [← sg_image, ← sg_ker, ← sg_inf]
    exact ((st j (f.image U)).add (st i (U ⊓ f.ker))).unique
      (by rw [add_comm, f.dim_inf_ker_add_image]; exact st i U)
  has := by
    obtain ⟨X⟩ := ‹Nonempty C.Obj›
    exact ⟨⟨(⊥ : X.Sub).obj, by rw [Obj.Sub.dim_obj, Obj.Sub.dim_bot]; trop⟩⟩
  sub := by
    rintro i _ ⟨U, rfl⟩
    refine ⟨⟨U.obj, by rw [U.dim_obj]; exact finite i U⟩,
      arrow U.inc, ⟨_, rfl⟩, (fun _ _ h => U.inc_injective h), ?_⟩
    calc (arrow U.inc).range = sg U.inc.range := by ext; simp [hx_mem, -Obj.Sub.inc_range]
         _ = sg U := by rw [U.inc_range]
  quo := by
    rintro i _ ⟨U, rfl⟩
    refine ⟨⟨U.quo, by rw [U.dim_quo]; trop [i.bound, finite i U]⟩,
      arrow U.proj, ⟨_, rfl⟩, (fun _ => U.proj_surjective _), ?_⟩
    rw [← sg_ker, U.proj_ker]
  prod i j := by
    refine ⟨⟨i.X ×ₕ j.X, by rw [HX.Obj.dim_prod]; trop [i.bound, j.bound]⟩,
      arrow (Hom.fst _ _), ⟨_, rfl⟩,
      arrow (Hom.snd _ _), ⟨_, rfl⟩,
      arrow (Hom.inl _ _), ⟨_, rfl⟩,
      arrow (Hom.inr _ _), ⟨_, rfl⟩,
      ?_, ?_⟩
    · intros; simp
    · intro; dsimp [carrier]; ext <;> simp

def raw : Cold C (present C).stage where
  mark X h := ((present C).obj ⟨X, h⟩).mark
  hom {X Y} h k f := (present C).hom (i := ⟨X, h⟩) (j := ⟨Y, k⟩)
    (f := arrow f) ⟨_, rfl⟩
  lifts {X} _ w := by
    obtain ⟨U, h⟩ : w.sg ∈ Set.range sg := w.adm
    exact ⟨U, fun z => show z ∈ w.sg ↔ _ from by rw [← h]; rfl⟩
  cuts {X} h U := ⟨⟨sg U, ⟨_, rfl⟩⟩, st ⟨X, h⟩ U, fun _ => Iff.rfl⟩

end Realize

namespace Cold

@[expose] public def Covers {D : Stage} (P : Cold C D) : Prop :=
  ∀ x, ∃ X, Nonempty (P.Link X x)

public theorem Covers.bounded {D : Stage} {P : Cold C D} (h : P.Covers) : D.Bounded := by
  refine ⟨{ X : C.Obj // X.dim ≼ 1 }, fun X => P.obj X X.property, fun x => ?_⟩
  obtain ⟨X, ⟨l⟩⟩ := h x
  exact ⟨⟨X, l.finite⟩, ⟨l.iso.symm⟩⟩

public theorem exists_cover (C : HX G κ) [Nonempty C.Obj] :
    ∃ (D : Stage) (P : Cold C D), P.Covers := by
  refine ⟨_, Realize.raw, fun x => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := (Realize.present C).cover x
  exact ⟨i.X, ⟨⟨i.bound, e⟩⟩⟩

end OAI.NumberTheory.ShaFiniteness.RC.Cold
