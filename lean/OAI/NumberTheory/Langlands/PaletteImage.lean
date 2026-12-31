module

public import OAI.NumberTheory.Langlands.CohomPalette
public import OAI.NumberTheory.Langlands.Hyper.Poly

/-!
# Image of the base, and transverse classes

Core algebra computation in full RingH. Diagonal interpretation to come.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper CategoryTheory

variable {A : Arena} {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module ℂ L]
  (P : Palette A L) (T : Trial ℂ C L)
  {W : Submodule ℂ L} {R : Arena} {p : A.Hom R}
variable {P T} (h : P.Input T J W p)

namespace Arena

def SHom.signed (f : A.Hom R) : A.signed.Hom R.signed where
  toAlgHom := AlgHom.ofLinearMap f.L.toLinearMap f.one' f.mul'
  degree := f.pres.degree

lemma SHom.lift_homog (hs : Function.Surjective p) {i x} (hx : R.gr.Homog i x) :
    ∃ y, A.gr.Homog i y ∧ p y = x :=
  let ⟨y,hy⟩ := hs x
  ⟨_, A.gr.homog_proj i y, by rw [← p.proj,hy,hx.proj_self]⟩

def Augmentation.alg (b : R.Augmentation) : R →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap b.L.toLinearMap b.one b.mul

lemma nil_two {x} (hx : R.gr.Homog 2 x) : IsNilpotent x := by
  have hh (n : ℕ) : R.gr.Homog (n*2) (x^n) := by
    induction n with
    | zero => simpa using R.homog_one
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact R.homog_mul ih hx
  exact ⟨R.gr.height+1, (hh _).zero_high (by omega)⟩

end Arena

namespace Palette.Input

include h

lemma ker_iff (q) : q ∈ P.family.ker W ↔ p.test q = 0 :=
  (forall_congr' fun φ => h.weight_zero (A.probe φ q)).trans (p.test_zero_iff h.sep q).symm

lemma p_d (q) (hq : q ∈ P.family.ker W) : p (A.relation.d q) = 0 := by
  rw [A.relation_d,map_neg,p.test_mu ((h.ker_iff _).mp hq),neg_zero]

lemma base_zero {x} (hx : p x = 0) : (P.stage T).base J x = 0 := by
  obtain ⟨s⟩ := h.solve
  obtain ⟨r⟩ := h.presents
  have hb := P.slot.stage_base_d (J := J) A.relation s _ ((h.ker_iff _).mpr (r.test x))
  rw [A.relation_d,r.defect,hx,map_zero,sub_zero,map_neg,neg_eq_zero] at hb
  exact hb

lemma surj : Function.Surjective p :=
  let ⟨r⟩ := h.presents; fun _ => ⟨_, r.split _⟩

def imageLinear : R →ₗ[ℂ] RingH J (P.stage T).V :=
  ((P.stage T).base J).toLinearMap.comp h.presents.some.sectionL.toLinearMap

lemma imageLinear_p (x) : h.imageLinear (p x) = (P.stage T).base J x :=
  sub_eq_zero.mp ((map_sub ((P.stage T).base J) _ _).symm.trans
    (h.base_zero (by rw [map_sub,sub_eq_zero]; exact h.presents.some.split _)))

/-- Model realization. -/
def image : R.signed.Hom ((P.stage T).ambient J) where
  toAlgHom := AlgHom.ofLinearMap h.imageLinear
    (by rw [← map_one p,imageLinear_p,map_one])
    (by
      intro x y
      obtain ⟨x,rfl⟩ := h.surj x
      obtain ⟨y,rfl⟩ := h.surj y
      rw [← map_mul,imageLinear_p,imageLinear_p,imageLinear_p,map_mul])
  degree := Grade.degree_zero_iff.mpr (by
    intro t x
    obtain ⟨x,rfl⟩ := h.surj x
    change ((P.stage T).ambient J).scale t (h.imageLinear _) = h.imageLinear (R.gr.scale t _)
    rw [imageLinear_p,p.scale,imageLinear_p]
    exact ((P.stage T).base J).scale _ _)

lemma image_p (x) : h.image (p x) = (P.stage T).base J x := h.imageLinear_p x

lemma mark_zero {l} (hl : l ∈ W) : (P.stage T).mark h.good l = 0 :=
  P.slot.stage_mark_zero _ _ h.solve.some ⟨l,hl⟩

variable {U : Type} [AddCommGroup U] [Module ℂ U] (l : U →ₗ[ℂ] L)

/-- Polynomial extension of model by marked classes. -/
def poly : (Poly.signed R.signed U).Hom ((P.stage T).ambient J) :=
  Poly.lift h.image ((P.stage T).mark h.good ∘ₗ l) (fun _ => P.homog_mark _ _)

lemma poly_C (x) : h.poly l (Poly.C _ _ x) = h.image x := Poly.lift_C ..

lemma poly_X (u) : h.poly l (Poly.X _ u) = (P.stage T).mark h.good (l u) := Poly.lift_X ..

variable [SplitResult]

theorem split_image :
    ∃ g : ((P.stage T).ambient J).Hom R.signed, Function.LeftInverse g h.image := by
  obtain ⟨g,hg⟩ := P.slot.stage_extend A.relation h.detected
    A.gr.from_zero A.label_from p.signed h.p_d
  refine ⟨g,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := h.surj x
  rw [image_p]
  exact hg x

theorem injective_image : Function.Injective h.image :=
  let ⟨_,hg⟩ := h.split_image; hg.injective

/-- Independence of transverse marked classes. -/
theorem split_poly (hl : ∀ u x, l u - P.σ x ∈ W → u = 0) :
    ∃ g : ((P.stage T).ambient J).Hom (Poly.signed R.signed U),
      Function.LeftInverse g (h.poly l) := by
  have ht : P.slot.Transverse l W := by
    intro q u he
    obtain ⟨e⟩ := h.augmented
    let φ := e.L.comp p.L
    have ht : P.slot.t φ = 1 := by change e.L (p 1) = _; rw [map_one,e.one]
    apply hl u (-A.probe φ q)
    rw [map_neg,sub_neg_eq_add,add_comm]
    have hv := he φ
    rw [ht,one_smul] at hv
    exact hv
  let c := Poly.C R.signed U
  have hz q (hq : q ∈ P.family.ker W) : c.comp p.signed (A.relation.d q) = 0 := by
    change c (p _) = 0
    rw [h.p_d q hq,map_zero]
  obtain ⟨g,hg,hx⟩ := P.slot.stage_assign A.relation h.good l _ (Poly.X _) (Poly.homog _)
    h.detected A.label_from (Poly.from_zero _ _ R.gr.from_zero) ht hz
  refine ⟨g, fun x => ?_⟩
  induction x using Free.induction R.signed (.pure ℂ U 2) with
  | base x =>
    obtain ⟨x,rfl⟩ := h.surj x
    change g (h.poly l (Poly.C _ _ _)) = _
    rw [poly_C,image_p]
    exact hg _
  | gen u =>
    change g (h.poly l (Poly.X _ _)) = _
    rw [poly_X]
    exact hx _
  | add _ _ hx hy => erw [map_add,map_add,hx,hy]
  | mul _ _ hx hy => erw [map_mul,map_mul,hx,hy]

omit [SplitResult] in
lemma mark_eq {v x} (e : v - P.σ x ∈ W) :
    (P.stage T).mark h.good v = h.image (p x.val) := by
  have hm := h.mark_zero e
  rw [map_sub,sub_eq_zero,P.mark_sigma] at hm
  rw [image_p,hm]

theorem nil_iff (v) :
    IsNilpotent ((P.stage T).mark h.good v) ↔ ∃ x, v - P.σ x ∈ W := by
  constructor
  · intro hv
    by_contra! he
    let l := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
    have hl u x (m : l u - P.σ x ∈ W) : u = 0 := by
      by_contra hu
      have hs : u⁻¹ • (u • v - P.σ x) ∈ W := W.smul_mem _ m
      rw [smul_sub,inv_smul_smul₀ hu,← map_smul] at hs
      exact he _ hs
    obtain ⟨g,hg⟩ := h.split_poly l hl
    rw [← show l 1 = v from one_smul ℂ v, ← h.poly_X] at hv
    have hm := hv.map g
    rw [hg] at hm
    exact Poly.not_nilpotent R.signed h.augmented.some.alg one_ne_zero hm
  · rintro ⟨x,e⟩
    rw [h.mark_eq e]
    exact (Arena.nil_two (p.homog x.prop)).map h.image

/-- Main matching criterion. -/
theorem match_iff (v y) :
    (P.stage T).mark h.good v = h.image y ↔ ∃ x, v - P.σ x ∈ W ∧ p x.val = y := by
  constructor
  · intro hv
    have hy : R.signed.Homog 2 y := fun t => h.injective_image (by
      rw [← h.image.scale,map_smul,← hv]
      exact P.homog_mark _ _ t)
    obtain ⟨x,e⟩ := (h.nil_iff v).mp (hv.symm ▸ (Arena.nil_two hy).map h.image)
    exact ⟨x,e,h.injective_image ((h.mark_eq e).symm.trans hv)⟩
  · rintro ⟨x,e,rfl⟩
    exact h.mark_eq e

theorem kernel_mark (v) : (P.stage T).mark h.good v = 0 ↔ v ∈ W := by
  refine ⟨fun hv => ?_, h.mark_zero⟩
  obtain ⟨x,e,hx⟩ := (h.match_iff v 0).mp (by rw [hv,map_zero])
  have ha := W.add_mem e ((h.weight_zero x).mpr hx)
  rwa [sub_add_cancel] at ha

end Palette.Input
end OAI.NumberTheory.Langlands
