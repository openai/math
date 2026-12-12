module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
public import OAI.NumberTheory.Transcendence.Geo.Cx.QisoLE

/-!
# Through-degree comparisons on cells

Edge-sharpened diagonal criteria for comparison maps on cohomology.
`qisoLE_cohNat` handles nonnegative cell degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open CategoryTheory Opposite Cx

universe u v
variable {C : Type*} [Category* C] (A : Cell C)
    {P : Cᵒᵖ ⥤ Cx.{u}} {Q : Cᵒᵖ ⥤ Cx.{v}} {f : NatX P Q}
    {n : ℤ}

/-- Cut retaining the vertices of bottom degree. -/
@[implicit_reducible] def cutBot : A.Cut where
  keep := A.BotDegree
  closed h _ := A.d_from_bot h _

lemma cutBot_keep (i) : A.cutBot.keep i ↔ A.BotDegree i := Iff.rfl

/-- Detection by the bottom edge, given vanishing at other vertices. -/
lemma zero_of_botRestr
    (h : ∀ i, ¬A.BotDegree i → Subsingleton ((P.obj (op (A.X i))).H (n - A.deg i)))
    (x : (A.coh P).H n)
    (h0 : ∀ i (hi : A.BotDegree i),
      A.botRestr P i hi (show A.deg i + (n - A.deg i) = n by omega) x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := A.cutBot.exact_of_botRestr_zero P (fun i => i.prop) x
    (fun i => ⟨_,_,h0 _ _⟩)
  have : Subsingleton ((A.cutBot.high.coh P).H n) :=
    A.cutBot.high.vanish fun i => h _ i.prop
  rw [Subsingleton.elim y 0, map_zero]

/-- Any class whose bottom restrictions lift, lifts; assuming
surjectivity on the diagonal (off-bottom) and injectivity on the
next diagonal (off-bottom). -/
lemma lift_cohNat_H
    (hs : ∀ i, ¬A.BotDegree i →
      Function.Surjective ((f.app (op (A.X i))).H (n - A.deg i)))
    (hi : ∀ i, ¬A.BotDegree i →
      Function.Injective ((f.app (op (A.X i))).H (n+1 - A.deg i)))
    (y : (A.coh Q).H n)
    (h : ∀ i (b : A.BotDegree i),
      A.botRestr Q i b (show A.deg i + (n - A.deg i) = n by omega) y
        ∈ Set.range ((f.app _).H _)) :
    y ∈ Set.range ((A.cohNat f).H n) := by
  apply ((fiber.les _).right rfl _).mp
  obtain ⟨z,hz⟩ := (iso_qiso (A.cohFiberIso f) _).2 (fiber.δ (A.cohNat f) rfl y)
  suffices z = 0 by rw [← hz, this, map_zero]
  refine A.zero_of_botRestr
    (fun i e => (fiber.H_zero_iff (by omega) _).mpr ⟨hs i e, hi i e⟩)
    z fun i b => ?_
  obtain ⟨x,hx⟩ := h i b
  rw [botRestr_apply, map_eq_zero_iff _ (AddEquiv.injective _)]
  apply (iso_qiso ((A.atom i).cohFiberIso f) _).1
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← cohFiberIso_naturality,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, hz, ← fiber.naturality, map_zero]
  apply ((fiber.les _).right rfl _).mpr
  have e : A.deg i + (n - A.deg i) = n := by omega
  refine ⟨(A.atomHEquiv P i e).symm x, (A.atomHEquiv Q i e).injective ?_⟩
  rw [atomHEquiv_nat, AddEquiv.apply_symm_apply]
  exact hx

lemma surj_cohNat_H
    (hs : ∀ i, Function.Surjective ((f.app (op (A.X i))).H (n - A.deg i)))
    (hi : ∀ i, ¬A.BotDegree i →
      Function.Injective ((f.app (op (A.X i))).H (n+1 - A.deg i))) :
    Function.Surjective ((A.cohNat f).H n) :=
  fun y => A.lift_cohNat_H (fun i _ => hs i) hi y fun i _ => hs i _

/-- Cut removing the vertices of top degree. -/
@[implicit_reducible] def cutTop : A.Cut where
  keep i := ¬ A.TopDegree i
  closed _ h := A.d_to_top (not_not.mp h) _

lemma cutTop_keep (i) : A.cutTop.keep i ↔ ¬ A.TopDegree i := Iff.rfl

lemma botRestr_cohNat (f : NatX P Q) (i : A.ι) (hi : A.BotDegree i)
    {k} (e : A.deg i + k = n) (x : (A.coh P).H n) :
    A.botRestr Q i hi e ((A.cohNat f).H n x) =
      (f.app _).H k (A.botRestr P i hi e x) := by
  rw [botRestr_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, cohNat_naturality,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, atomHEquiv_nat, botRestr_apply]

lemma inj_cohNat_H_pure (hd : ∀ i, A.BotDegree i)
    (hi : ∀ i, Function.Injective ((f.app (op (A.X i))).H (n - A.deg i))) :
    Function.Injective ((A.cohNat f).H n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx =>
    A.zero_of_botRestr (fun i h => (h (hd i)).elim) x fun i b => ?_
  apply hi
  rw [← botRestr_cohNat, hx, map_zero, map_zero]

lemma inj_cohNat_H
    (hi : ∀ i, Function.Injective ((f.app (op (A.X i))).H (n - A.deg i)))
    (hs : ∀ i, ¬A.TopDegree i →
      Function.Surjective ((f.app (op (A.X i))).H (n-1 - A.deg i))) :
    Function.Injective ((A.cohNat f).H n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := ((fiber.les _).mid _ x).mp hx
  obtain ⟨z,rfl⟩ := (iso_qiso (A.cohFiberIso f) _).2 y
  have : Subsingleton ((A.cutTop.low.coh f.fiberPs).H n) :=
    A.cutTop.low.vanish fun i =>
      (fiber.H_zero_iff (by rw [Cut.low_deg]; omega) _).mpr ⟨hs _ i.prop, hi _⟩
  obtain ⟨w,rfl⟩ :=
    ((A.cutTop.shortExact f.fiberPs).exact_mid n z).mp (Subsingleton.elim ..)
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, cohFiberIso_π,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← cohNat_naturality,
    ← cohFiberIso_π, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  suffices ((fiber.π _).comp (A.cutTop.high.cohFiberIso f).hom).H n w = 0 by
    rw [this,map_zero]
  apply A.cutTop.high.inj_cohNat_H_pure
    (fun i j => (not_not.mp (show ¬¬ A.TopDegree j.val from j.prop)) i.val)
    (fun i => hi _)
  rw [map_zero, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact ((fiber.les _).mid _ _).mpr ⟨_,rfl⟩

lemma qisoLE_cohNat' {b k d : ℤ} (e : d + k = b) (hd : ∀ i, d ≤ A.deg i)
    (h : ∀ i, (f.app (op (A.X i))).QisoLE k) :
    (A.cohNat f).QisoLE b := by
  intro n hn
  have hb (i) := h i (n - A.deg i) (by have := hd i; omega)
  refine ⟨A.inj_cohNat_H (fun i => (hb i).1) (fun i _ => ?_),
    A.surj_cohNat_H (fun i => (hb i).2) (fun i g => ?_)⟩
  · exact (h i _ (by have := hd i; omega)).2
  · obtain ⟨j,g⟩ := not_forall.mp g
    exact (h i _ (by have := hd j; omega)).1

lemma qisoLE_cohNat {b : ℤ} (hd : ∀ i, 0 ≤ A.deg i)
    (h : ∀ i, (f.app (op (A.X i))).QisoLE b) : (A.cohNat f).QisoLE b :=
  A.qisoLE_cohNat' (zero_add _) hd h

lemma qisoLE_cohTrans {Q : Cᵒᵖ ⥤ Cx.{u}} {f : P ⟶ Q} {b : ℤ}
    (hd : ∀ i, 0 ≤ A.deg i)
    (h : ∀ i, (f.app (op (A.X i))).QisoLE b) : (A.cohTrans f).QisoLE b :=
  A.qisoLE_cohNat (f := .ofNatTrans f) hd h

variable {D : Type*} [Category* D] (F : C ⥤ D)
    {S : Dᵒᵖ ⥤ Cx.{v}} {a : NatX P (F.op ⋙ S)}

lemma qisoLE_cohAlong' {b k d : ℤ} (e : d + k = b) (hd : ∀ i, d ≤ A.deg i)
    (h : ∀ i, (a.app (op (A.X i))).QisoLE k) :
    (A.cohAlong F a).QisoLE b := by
  rw [cohAlong_eq]
  exact ((iso_qiso (A.cohMapIso F S).symm).qisoLE b).comp (A.qisoLE_cohNat' e hd h)

lemma qisoLE_cohAlong {b : ℤ} (hd : ∀ i, 0 ≤ A.deg i)
    (h : ∀ i, (a.app (op (A.X i))).QisoLE b) :
    (A.cohAlong F a).QisoLE b :=
  A.qisoLE_cohAlong' F (zero_add _) hd h

end OAI.NumberTheory.Transcendence.Cell
