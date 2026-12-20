module

public import OAI.NumberTheory.ShaFiniteness.Initial.Venue
public import OAI.NumberTheory.RankCircuits.HX.Quotient

/-!
# Panelwise addition

Splitting slope and leakage by an orthogonal system of central idempotents.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Panels
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ}
variable {I : Type} (P : Panels H I)
variable {X Y : H.Obj} {s : Obs G} {U : X.Sub}

theorem natural_apply (i) (f : X ⟶ₕ Y) (x : X.El s) :
    P.proj i Y (f x) = f (P.proj i X x) := by
  rw [← Hom.comp_apply, P.natural, Hom.comp_apply]

theorem idem_apply (i) (x : X.El s) :
    P.proj i X (P.proj i X x) = P.proj i X x := by
  rw [← Hom.comp_apply,P.idem]

theorem orthog_apply {i j} (h : i ≠ j) (x : X.El s) :
    P.proj i X (P.proj j X x) = 0 := by
  rw [← Hom.comp_apply,P.orthog h, Hom.zero_apply]

theorem proj_mem (i) {x : X.El s} (h : x ∈ₕ U) : P.proj i X x ∈ₕ U := by
  obtain ⟨y,rfl⟩ := Sub.exists_inc h
  rw [P.natural_apply]
  exact U.inc_mem _

theorem mem_image (i) {x : X.El s} :
    x ∈ₕ (P.proj i X).image U ↔ x ∈ₕ U ∧ P.proj i X x = x := by
  rw [Hom.mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨P.proj_mem i h,P.idem_apply ..⟩
  · exact fun ⟨h,e⟩ => ⟨x,h,e⟩

theorem image_le (i) (U : X.Sub) : (P.proj i X).image U ≤ U := by
  intro _ _ hx
  exact ((P.mem_image i).mp hx).1

theorem image_inf (i) (U V : X.Sub) :
    (P.proj i X).image (U ⊓ V) = (P.proj i X).image U ⊓ (P.proj i X).image V := by
  ext
  simp only [mem_image,Sub.mem_inf]
  tauto

theorem sum_mem_sup (F : Finset I) {x : X.El s} (hx : x ∈ₕ U) :
    (∑ i ∈ F, P.proj i X) x ∈ₕ F.sup (fun i => (P.proj i X).image U) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F h ih =>
    rw [Finset.sum_insert h, Finset.sup_insert, Hom.add_apply]
    exact Sub.mem_sup.mpr ⟨_, Hom.mem_image.mpr ⟨x,hx,rfl⟩, _, ih, rfl⟩


theorem dim_sup (F : Finset I) (U : X.Sub) :
    (F.sup (fun i => (P.proj i X).image U)).dim = ∑ i ∈ F, ((P.proj i X).image U).dim := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F h ih =>
    have ker : (F.sup (fun j => (P.proj j X).image U)) ≤ (P.proj i X).ker := by
      apply Finset.sup_le
      intro j hj _ x hx
      obtain ⟨x,_,rfl⟩ := Hom.mem_image.mp hx
      exact Hom.mem_ker.mpr (P.orthog_apply (ne_of_mem_of_not_mem hj h).symm x)
    have dis : (P.proj i X).image U ⊓ F.sup (fun j => (P.proj j X).image U) = ⊥ := by
      apply bot_unique
      intro _ x hx
      rw [Sub.mem_inf,mem_image] at hx
      exact Sub.mem_bot.mpr (hx.1.2.symm.trans (Hom.mem_ker.mp (ker hx.2)))
    rw [Finset.sum_insert h, Finset.sup_insert, ← ih, ← Sub.dim_inf_add_sup, dis,
      Sub.dim_bot,zero_add]

variable [Fintype I]

theorem sup_image (U : X.Sub) : Finset.univ.sup (fun i => (P.proj i X).image U) = U := by
  apply le_antisymm (Finset.sup_le (fun i _ => P.image_le ..))
  intro _ _ hx
  simpa only [P.total, Hom.id_apply] using P.sum_mem_sup Finset.univ hx


theorem sum_dim (U : X.Sub) : ∑ i, ((P.proj i X).image U).dim = U.dim := by
  rw [← P.dim_sup, P.sup_image]

theorem sum_leak (U V : X.Sub) :
    ∑ i, ((P.proj i X).image U).leak ((P.proj i X).image V) = U.leak V := by
  simp_rw [Sub.leak_eq, ← Hom.image_sup, Finset.sum_sub_distrib, P.sum_dim]

end OAI.NumberTheory.ShaFiniteness.Panels
