module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Actual
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous

/-! # Restricting generators and presentations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k] {D : Display k} {P : Type}
variable (U : Setup D P)

section basic
variable {X Y : D.Test}

lemma ts_res (f : Y ⟶ X) : resm U.ts f = (U.family.hom f).tmap := rfl

omit [Points k] in
lemma ds_res (f : Y ⟶ X) : resm U.ds f = (U.family.hom f).dmap := rfl

omit [Points k] in
lemma res_dsym (f : Y ⟶ X) {y} (hy : (U.dec X).DOk y) :
    resm U.ds f ((U.dec X).dsym y) = (U.dec Y).dsym ((U.family.hom f).dSeq y) :=
  (U.family.hom f).dmap_dsym hy

lemma tensor_zero (X) : U.tensor X 0 = 0 := by
  simp only [tensor, Pi.zero_apply, map_zero]
  exact map_zero (U.dec X).tsq

lemma tensor_add (X x x') :
    U.tensor X (x+x') = U.tensor X x + U.tensor X x' := by
  unfold tensor
  rw [← map_add]
  exact congrArg _ (funext fun _ => map_add ..)

lemma tensor_neg (X x) : U.tensor X (-x) = - U.tensor X x :=
  eq_neg_of_add_eq_zero_left (by rw [← tensor_add, neg_add_cancel, tensor_zero])

lemma tensor_sub (X x x') :
    U.tensor X (x-x') = U.tensor X x - U.tensor X x' := by
  rw [sub_eq_add_neg, tensor_add, tensor_neg, sub_eq_add_neg]

lemma tensor_rat (X) (c : ℚ) (x) : U.tensor X (c • x) = (c : ℝ) • U.tensor X x := by
  let F : (ℕ → U.SquarePt X) →+ VAt U.ts X := ⟨⟨_, U.tensor_zero X⟩, U.tensor_add X⟩
  simpa only [Rat.cast_id] using! map_ratCast_smul F ℚ ℝ c x

end basic

variable {D' : Display k} {P' : Type} (U' : Setup D' P')

lemma map_tensor [HaveOmega k] {X Y} {f}
    (hf : (U.dec X).Hom (U'.dec Y) f) (x) :
    hf.tmap (U.tensor X x) =
      U'.tensor Y (fun i => Square.map hf.stillMap (x i)) := by
  rw [tensor, Deco.Hom.tmap_tsq, tensor]
  exact congrArg _ (funext fun _ => hf.map_stillQ _)

lemma res_tensor [HaveOmega k] {X Y} (f : Y ⟶ X) (x) :
    resm U.ts f (U.tensor X x) =
      U.tensor Y (fun i => Square.map (U.family.hom f).stillMap (x i)) :=
  U.map_tensor U _ x

variable [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]
variable [AddCommGroup P'] [Module ℝ P'] [Lattice P'] [U'.Good]

theorem ts_sheaf [IsSite D] : Presheaf.IsSheaf D.J U.ts :=
  U.family.displayMap.isSheaf (Deco.isSheaf_t k)

omit [Points k] in
theorem ds_sheaf [IsSite D] : Presheaf.IsSheaf D.J U.ds :=
  U.family.displayMap.isSheaf (Deco.isSheaf_d k)

variable {U U'} {X : D.Test} {s : U.ord.S} {p e : P}

lemma row_iff {x y} :
    U.Row X s p e x y ↔ ∃ a b,
      Phi.LiftOf (U.dec X).Still.subtype x a ∧
      U.ord.Trace s X p e b ∧
      y = Trop.map ((U.dec X).inc ≫ (U.dec X).mer).hom a - Trop.map (U.toMer s X).hom b :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨U.access s X, h⟩⟩

omit [Points k] in
lemma trop_comp {A B C : CommAlgCat.{0} k} (f : A ⟶ B) (g : B ⟶ C) (x) :
    Trop.map (f ≫ g).hom x = Trop.map g.hom (Trop.map f.hom x) :=
  Trop.map_comp ..


lemma Row.map {x y} (h : U.Row X s p e x y) {Y : D'.Test} {t : U'.ord.S} {p' e' : P'}
    {f} (hf : (U.dec X).Hom (U'.dec Y) f) (g : U.ord.O s X ⟶ U'.ord.O t Y)
    (hg : g ≫ U'.toMer t Y = U.toMer s X ≫ hf.merMap)
    (ht : ∀ a, U.ord.Trace s X p e a → U'.ord.Trace t Y p' e' (Trop.map g.hom a)) :
    U'.Row Y t p' e' (Square.map hf.stillMap x) (Trop.map hf.merMap.hom y) := by
  obtain ⟨_,_,ha,hb,rfl⟩ := row_iff.mp h
  refine row_iff.mpr ⟨_, _, ha.map hf.stillMap hf.pbMap (fun _ => rfl), ht _ hb, ?_⟩
  rw [map_sub, ← trop_comp, ← trop_comp, ← trop_comp, ← trop_comp, hg,
    Category.assoc, hf.mer_merMap, ← Category.assoc, ← Category.assoc, hf.pbMap_inc]

lemma Row.pull {x y} (h : U.Row X s p e x y) {Y} (f : Y ⟶ X) :
    U.Row Y s p e (Square.map (U.family.hom f).stillMap x)
      (Trop.map (U.family.hom f).merMap.hom y) := by
  exact h.map _ _ (U.pull_toMer s f) (fun _ hb => hb.pull f)

lemma Packet.pull {x y} (h : U.Packet X s p x y) {Y} (f : Y ⟶ X) :
    U.Packet Y s p (fun i => Square.map (U.family.hom f).stillMap (x i))
      ((U.family.hom f).dSeq y) where
  fit := h.fit
  ok := h.ok.map _
  rows := by
    obtain ⟨_, hr,hr',_, hε,hε',h⟩ := h.rows
    exact ⟨_, hr,hr',_, hε,hε', fun i => (h i).pull f⟩

variable [HaveOmega k]

lemma Gen.pull {t d} (h : U.Gen X t p d) {Y} (f : Y ⟶ X) :
    U.Gen Y (resm U.ts f t) p (resm U.ds f d) := by
  obtain ⟨_,x,_,h,rfl,rfl⟩ := h
  exact ⟨_,_,_,h.pull f, (U.res_tensor f x).symm, (U.res_dsym f h.ok).symm⟩

lemma Gen.presented {t d} (h : U.Gen X t p d) : U.ext.Presented t p d :=
  fun _ f => Submodule.subset_span (h.pull f)

lemma Packet.presented {x y} (h : U.Packet X s p x y) :
    U.ext.Presented (U.tensor X x) p ((U.dec X).dsym y) :=
  Gen.presented ⟨_,_,_,h,rfl,rfl⟩

lemma present_eq (U : Setup D P) [U.Good] (X) : U.ext.present.on X = U.span X :=
  le_antisymm (VSub.interior_le ..) (Submodule.span_le.mpr fun _ hz => Gen.presented hz)

lemma presented_iff {t : VAt U.ts X} {d} :
    U.ext.Presented t p d ↔ ((t,p),d) ∈ U.span X := by
  rw [Extension.Presented, present_eq]


/-- Induct on a finite real linear combination of generators. -/
@[elab_as_elim]
lemma presented_induction {t : VAt U.ts X} {d}
    (h : U.ext.Presented t p d) {motive : VAt U.ts X → P → VAt U.ds X → Prop}
    (gen : ∀ s q x y, U.Packet X s q x y →
      motive (U.tensor X x) q ((U.dec X).dsym y))
    (zero : motive 0 0 0)
    (add : ∀ t p d t' p' d', motive t p d → motive t' p' d' →
      motive (t+t') (p+p') (d+d'))
    (smul : ∀ (c : ℝ) t p d, motive t p d → motive (c • t) (c • p) (c • d)) :
    motive t p d := by
  refine Submodule.span_induction (M := (VAt U.ts X × P) × VAt U.ds X)
    (p := fun z _ => motive z.1.1 z.1.2 z.2)
    ?_ zero (fun _ _ _ _ hx hy => add _ _ _ _ _ _ hx hy)
    (fun c _ _ hx => smul c _ _ _ hx) (presented_iff.mp h)
  rintro ⟨⟨_,q⟩,_⟩ ⟨s,x,y,hx,h1,h2⟩
  dsimp only at h1 h2
  subst_vars
  exact gen s q x y hx

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
