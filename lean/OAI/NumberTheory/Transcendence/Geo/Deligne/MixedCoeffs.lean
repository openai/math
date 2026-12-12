module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Weight
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedComplex

/-!
# Recognizing diagrams of mixed Hodge complexes from sheaf criteria

Use `CxSh.Log.Opposed` objectwise.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence
open Deligne

namespace CxSh.Log

variable {S : Site} {L : CxSh S} {W : L.WFil}

lemma positive_cutFil (h : W.Positive) (p) :
    (cutFil W p).Positive where
  nonneg := Subcomplex.isGE_cx _ h.nonneg
  bot m hm x i := by
    refine bot_unique fun y hy => AddSubgroup.mem_bot.mpr (Subtype.ext ?_)
    exact AddSubgroup.mem_bot.mp ((h.bot m hm x i).le hy)
  top m i hi x := by
    refine top_unique fun y _ => ?_
    exact (h.top m i hi x).ge trivial

lemma cutMap_full (h : W.Positive) (m) :
    (cutMap W 0 m).Qiso := by
  intro x
  refine Cx.Hom.qiso_of_bijective _ fun i => ?_
  rcases lt_or_ge i 0 with hi|hi
  · have g : (gr W m).IsGE 0 :=
      Subcomplex.isGE_quot _ (Subcomplex.isGE_cx _ h.nonneg)
    exact Cx.bijective_of_subsingletons _ ((isCut_cutMap ..).ge x i hi) (g x i hi)
  · exact (isCut_cutMap ..).bijective x i hi

end CxSh.Log

namespace Coeffs.Log

universe u v
variable {J : Type*} [Category* J] {S : Sites.{u} J}
  {L R : Coeffs.{u,v} S}

@[implicit_reducible] def trunc (L : Coeffs S) := Rfil (WFil.trunc L)

@[implicit_reducible] def truncMap (f : L.Hom R) :
    trunc L ⟶ trunc R :=
  f.Rfil (truncLE.mapsTo' f)

lemma trunc_positive (h : ∀ i, (L.obj i).IsGE 0) : (trunc L).Positive :=
  Rfil_positive (W := WFil.trunc L)
    (fun i => CxSh.WFil.positive_trunc (h i))

lemma qiso_gr_truncMap {f : L.Hom R} (h : f.Qiso) (m) :
    ((truncMap f).gr m).Qiso :=
  fun i => (CxSh.Log.trunc_qiso (h i.unop) m).rg

@[implicit_reducible] def truncInc {W : L.WFil} (h : WFil.trunc L ≤ W) :
    trunc L ⟶ Rfil W :=
  (Hom.id L).Rfil (fun m => Hom.mapsTo_id.mpr (h m))

@[implicit_reducible] def cutFil (W : L.WFil) (p : ℤ) : (L.cut p).cx.WFil where
  toFun m := (W m).comap (L.cut p).ι
  monotone' _ _ h i x n _ hy := W.monotone h i x n hy

@[implicit_reducible] def cutInc (W : L.WFil) (p : ℤ) :
    Rfil (cutFil W p) ⟶ Rfil W :=
  (L.cut p).ι.Rfil (fun _ _ _ _ _ hy => hy)

structure Pure (W : L.WFil) (f : L.Hom R) (σ : R.Hom R) : Prop where
  nonneg i : (R.obj i).IsGE 0
  qiso : σ.Qiso
  opposed i : CxSh.Log.Opposed (W.obj i) (f.app i) (σ.app i)

variable {W : L.WFil} {f : L.Hom R} {σ : R.Hom R}

lemma Pure.le (h : Pure W f σ) : WFil.trunc L ≤ W :=
  fun m i => (h.opposed i).le m

attribute [local irreducible] CxSh.Hom.rg Cx.Hom.H Cx.H CxSh.sectionCx CxSh.god
theorem Pure.isMixed (h : Pure W f σ) :
    IsMixed (cutInc W) (truncInc h.le)
      (truncMap f) (truncMap (σ.comp f)) where
  positiveF p := Rfil_positive (fun i => CxSh.Log.positive_cutFil (h.opposed i).positive p)
  positiveL := Rfil_positive (fun i => (h.opposed i).positive)
  positiveT := trunc_positive (fun i => (h.opposed i).positive.nonneg)
  positiveC := trunc_positive h.nonneg
  anti {p q} hpq := by
    let g := Subcomplex.inclusion (cut.antitone (X := L) hpq)
    refine ⟨g.Rfil (fun _ _ _ _ _ hy => hy), WDiag.Hom.ext ?_⟩
    change (L.cut p).ι.rg.comp g.rg = _
    rw [← Hom.rg_comp]; rfl
  full m i := (CxSh.Log.cutMap_full (h.opposed i.unop).positive m).rg
  gr_t m i := ((h.opposed i.unop).weight_qiso m).rg
  gr_c m := qiso_gr_truncMap (fun i => (h.opposed i).qi) m
  gr_d m := qiso_gr_truncMap (fun i => (h.qiso i).comp (h.opposed i).qi) m
  joint i := (h.opposed i.unop).joint

/-! ## Consequences on integrated cohomology -/

variable (h : Pure W f σ) (I : Integrator Jᵒᵖ)
include h

lemma Pure.injective_cut (p n) :
    Injective (I.hmap (L.cut p).ι.rg n) :=
  h.isMixed.injective_F I p n

variable {B : Coeffs.{u,v} S} (hB : ∀ i, (B.obj i).IsGE 0)
  {b : B.Hom R} (hb : b.Qiso)

include hB hb

lemma Pure.injective_dec (w n) :
    Injective (I.hmap ((trunc B).dec.inc w) n) :=
  h.isMixed.injective_W I (truncMap b) (trunc_positive hB) (qiso_gr_truncMap hb) w n

theorem Pure.identify {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B.Rsections) {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap ((trunc B).dec.inc w) n y = e x)
    (hp : ∀ p x z, I.hmap f.rg n z = I.hmap b.rg n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (L.cut p).ι.rg n y = z))
    (hq : ∀ p x z, I.hmap (σ.comp f).rg n z = I.hmap b.rg n (e x) →
      (x ∈ Q p ↔ ∃ y, I.hmap (L.cut p).ι.rg n y = z)) :
    Groups.IsOpposed W P Q := by
  refine h.isMixed.identify I (truncMap b) (trunc_positive hB) (qiso_gr_truncMap hb) e hw ?_ ?_
  · intro p x z hz
    change _ ↔ ∃ y, I.hmap (L.cut p).ι.rg n y = I.hmap (Hom.id _).rg n z
    rw [Hom.rg_id, Integrator.hmap_id]
    exact hp p x z hz
  · intro p x z hz
    change _ ↔ ∃ y, I.hmap (L.cut p).ι.rg n y = I.hmap (Hom.id _).rg n z
    rw [Hom.rg_id, Integrator.hmap_id]
    exact hq p x z hz

end Coeffs.Log
end OAI.NumberTheory.Transcendence
