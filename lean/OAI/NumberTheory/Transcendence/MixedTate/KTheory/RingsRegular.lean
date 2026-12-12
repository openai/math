module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsLocalization
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsTrace
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelStatement
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsFields
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PDSpec
public import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring
public import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # G-theory comparison, excision, and arithmetic

Apply our exact-category K model to presented modules to get G (on noetherian rings).
Compare with the projective-module model K via resolution on regular rings
(here: noetherian with each presented module of finite projective dimension).
Use dévissage for modules supported on a closed set; two applications:

* Nisnevich excision on smooth algebras.
* Show rational K in degrees ≥ 2 doesn't change (we need only surjectivity) passing
  from the ring of integers to the number field. Combined with the Borel node on
  GL homology, get our rank bound.

-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

namespace Presented

variable {R : Type} [CommRing R]

/-- Modules of bounded projective dimension. -/
def pd (R : Type) [CommRing R] (n : ℕ) : ObjectProperty (Presented R) :=
  fun X => HasProjectiveDimensionLE ((realize R).obj X) n

variable {X Y Z : Presented R} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The short complex of modules attached to a SES of presentations. -/
def realizeSES (s : SES f g) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk ((realize R).map f) ((realize R).map g) (by
    rw [← Functor.map_comp, s.comp_zero]; rfl)

theorem realize_shortExact (s : SES f g) : (realizeSES s).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    s.shortExact.exact s.shortExact.inj s.shortExact.surj

variable (R)

theorem pd_zero : pd R 0 = projective R := by
  funext X
  rw [pd, ← projective_iff_hasProjectiveDimensionLE_zero]
  exact propext (IsProjective.iff_projective (R := R) X).symm

theorem pd_mono : Monotone (pd R) := by
  intro m n le X h
  unfold pd at *
  exact hasProjectiveDimensionLT_of_ge _ _ _ (Nat.succ_le_succ le)

theorem projective_le_pd (n : ℕ) : projective R ≤ pd R n :=
  pd_zero R ▸ pd_mono R (Nat.zero_le n)

theorem pd_closed (n : ℕ) : ClosedExt (pd R n) where
  zero z := projective_le_pd R n _ (closedExt_projective.zero z)
  middle s := (realize_shortExact s).hasProjectiveDimensionLT_X₂ _

variable {R}

theorem pd_shift (s : SES f g) (n : ℕ) : pd R n Y → pd R (n+1) Z → pd R n X :=
  (realize_shortExact s).hasProjectiveDimensionLT_X₁ _

instance (n : ℕ) : IsExact (pd R n).FullSubcategory :=
  (pd_closed R n).isExact

theorem cover [IsNoetherianRing R] (X : Presented R) :
    ∃ (A B : Presented R) (f : A ⟶ B) (g : B ⟶ X), SES f g ∧ projective R B := by
  obtain ⟨g, e⟩ := free_cover X
  obtain ⟨A, f, s⟩ := adEpi_iff_of_noetherian.mpr e.surjective
  exact ⟨A, _, f, g, s, (ProjMod.free R X.m).property⟩

theorem pd_resolves (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    Resolves (inside (pd R n) (pd R (n+1))) := by
  have le := pd_mono R (Nat.le_succ n)
  apply resolves_inside le (pd_closed R n)
  · intro _ _ _ _ _ s y z
    exact pd_shift s n y (le _ z)
  · intro X x
    obtain ⟨A, B, f, g, s, b⟩ := cover X
    have h := projective_le_pd R n _ b
    exact ⟨A, B, f, g, s, pd_shift s n h x, h⟩

end Presented

/-- The regularity hypothesis we'll need. -/
structure Regular (R : Type) [CommRing R] : Prop where
  noeth : IsNoetherianRing R
  union (X : Presented R) : ∃ n, Presented.pd R n X

namespace Regular

open Presented

theorem dedekind (R : Type) [CommRing R] [IsDedekindDomain R] :
    Regular R := by
  refine ⟨inferInstance, fun X => ?_⟩
  obtain ⟨A, B, f, g, s, b⟩ := cover X
  change Module.Projective R B at b
  have : Module.IsTorsionFree R A :=
    Function.Injective.moduleIsTorsionFree _ s.shortExact.inj (map_smul f.lin)
  have a : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  exact ⟨1, (realize_shortExact s).hasProjectiveDimensionLT_X₃ 1
    (projective_le_pd R 0 A a) (projective_le_pd R 1 B b)⟩

theorem field (k : Type) [Field k] : Regular k := dedekind k

theorem finite (R : Type) [CommRing R] [Finite R] [IsReduced R] : Regular R :=
  have : IsArtinianRing R := isArtinian_of_finite
  have := IsArtinianRing.isSemisimpleRing_of_isReduced R
  ⟨inferInstance, fun X => ⟨0, projective_le_pd R 0 X
    (Module.projective_of_isSemisimpleRing R X)⟩⟩

theorem smooth (pd : SmoothPD.{0}) {k : Type} [Field k] {R : Type} [CommRing R]
    {f : k →+* R} (h : f.Smooth) : Regular R := by
  algebraize [f]
  exact ⟨Algebra.FiniteType.isNoetherianRing k R, fun X => pd k R (ModuleCat.of R X)⟩

end Regular

/-! ## Union and nested subcategory tools -/

open Cx

namespace ExactKModel

variable (M : ExactKModel)

section

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
  {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
  {E : Type} [SmallCategory E] [Preadditive E] [Probes E]

variable {F : C ⥤ D} {G : D ⥤ E}

theorem qiso_iso {F' : C ⥤ D} (e : F ≅ F') (h : (M.map F).Qiso) :
    (M.map F').Qiso := by
  intro i
  rw [← M.map_H_iso e i]
  exact h i

theorem qiso_comp (hf : IsExactFn F) (hg : IsExactFn G)
    (a : (M.map F).Qiso) (b : (M.map G).Qiso) :
    (M.map (F ⋙ G)).Qiso :=
  (M.map_comp hf hg).symm ▸ b.comp a

theorem qiso_cancel_first (hf : IsExactFn F) (hg : IsExactFn G)
    (a : (M.map F).Qiso) (b : (M.map (F ⋙ G)).Qiso) :
    (M.map G).Qiso :=
  a.cancel_right (by rw [M.map_comp hf hg] at b; exact b)

theorem qiso_cancel_last (hf : IsExactFn F) (hg : IsExactFn G)
    (a : (M.map G).Qiso) (b : (M.map (F ⋙ G)).Qiso) :
    (M.map F).Qiso :=
  a.cancel_left (by rw [M.map_comp hf hg] at b; exact b)

variable {P Q : ObjectProperty C}

theorem qiso_inside_iff (h : P ≤ Q) :
    (M.map (ObjectProperty.ιOfLE h)).Qiso ↔ (M.map (inside P Q).ι).Qiso :=
  let e := nest_exactEquiv h
  ⟨M.qiso_cancel_first e.exact (.full_ι _) (M.qiso_of_equiv e),
   M.qiso_comp e.exact (.full_ι _) (M.qiso_of_equiv e)⟩

/-- If an increasing union has all transition maps K-isomorphisms,
the first inclusion is one too. -/
theorem qiso_chain (S : ℕ → ObjectProperty C) (mono : Monotone S)
    (cv : ∀ x, ∃ n, S n x)
    (step : ∀ n, (M.map (ObjectProperty.ιOfLE (mono (Nat.le_succ n)))).Qiso) :
    (M.map (S 0).ι).Qiso := by
  have all (n : ℕ) : (M.map (ObjectProperty.ιOfLE (mono (Nat.zero_le n)))).Qiso := by
    induction n with
    | zero =>
      change (M.map (𝟭 _)).Qiso
      rw [M.map_id]
      exact Hom.qiso_id
    | succ n ih =>
      exact M.qiso_comp (.ιOfLE (mono (Nat.zero_le n))) (.ιOfLE (mono (Nat.le_succ n))) ih (step n)
  intro i
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨n, _, e⟩ := M.union_zero S mono.directed_le cv 0 x h
    exact (all n i).1 (e.trans (map_zero _).symm)
  · intro x
    obtain ⟨n, y, rfl⟩ := M.union_surj S mono.directed_le cv x
    obtain ⟨z, rfl⟩ := (all n i).2 y
    exact ⟨z, M.H_comp (.ιOfLE (mono (Nat.zero_le n))) (.full_ι (S n)) z⟩

theorem qiso_chain_inside (S : ℕ → ObjectProperty C) (mono : Monotone S)
    (le : ∀ n, S n ≤ Q)
    (cv : ∀ x, Q x → ∃ n, S n x)
    (step : ∀ n, (M.map (ObjectProperty.ιOfLE (mono (Nat.le_succ n)))).Qiso) :
    (M.map (ObjectProperty.ιOfLE (le 0))).Qiso := by
  rw [qiso_inside_iff]
  refine M.qiso_chain (fun n => inside (S n) Q) (fun _ _ h => inside_mono (mono h))
    (fun x => cv _ x.property) ?_
  intro n
  let e := nest_exactEquiv (le n)
  let e' := nest_exactEquiv (le (n+1))
  refine M.qiso_cancel_first e.exact (.ιOfLE _) (M.qiso_of_equiv e) ?_
  have := M.qiso_comp (.ιOfLE (mono (Nat.le_succ n))) e'.exact (step n) (M.qiso_of_equiv e')
  exact this

theorem union_surj_inside {I : Type} [Nonempty I]
    (S : I → ObjectProperty C) (dir : Directed (· ≤ ·) S)
    (cv : ∀ x, Q x ↔ ∃ t, S t x)
    {i : ℤ} (x : (M.K Q.FullSubcategory).H i) :
    ∃ t, ∃ le : S t ≤ Q, ∃ y, (M.map (ObjectProperty.ιOfLE le)).H i y = x := by
  have d : Directed (· ≤ ·) (fun t => inside (S t) Q) := by
    intro s t
    obtain ⟨u, a, b⟩ := dir s t
    exact ⟨u, inside_mono a, inside_mono b⟩
  obtain ⟨t, z, rfl⟩ := M.union_surj _ d (fun y => (cv _).mp y.property) x
  have le : S t ≤ Q := fun _ h => (cv _).mpr ⟨t, h⟩
  let e := nest_exactEquiv le
  obtain ⟨y, rfl⟩ := (M.qiso_of_equiv e i).2 z
  exact ⟨t, le, y, M.H_comp e.exact (.full_ι _) y⟩

end

/-! ## K and G -/

open Presented

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev G (R : Type) [CommRing R] := M.K (Presented R)

abbrev gmap (f : R →+* S) : M.G R ⟶ M.G S := M.map (baseChange f)

/-- Comparison on projectives. -/
abbrev compare (R : Type) [CommRing R] : M.K (ProjMod R) ⟶ M.G R :=
  M.map (ProjMod.includeProj R)

theorem qiso_compare (h : Regular R) : (M.compare R).Qiso := by
  have := h.noeth
  change (M.map (projective R).ι).Qiso
  rw [← pd_zero]
  exact M.qiso_chain _ (pd_mono R) h.union (fun n =>
    (M.qiso_inside_iff _).mpr (M.resolution (pd_resolves R n)))

theorem compare_nat {f : R →+* S} (h : IsExactFn (baseChange f)) :
    M.map (ProjMod.baseChange f) ≫ M.compare S = M.compare R ≫ M.gmap f :=
  (M.map_comp (ProjMod.isExactFn_baseChange f) ProjMod.isExactFn_includeProj).symm.trans
    (M.map_comp ProjMod.isExactFn_includeProj h)

theorem gmap_comp {f : R →+* S} {g : S →+* T}
    (h : IsExactFn (baseChange f)) (e : IsExactFn (baseChange g)) :
    M.gmap (g.comp f) = M.gmap f ≫ M.gmap g :=
  (congrArg _ (baseChange_comp ..)).trans (M.map_comp h e)

/-! ## Support -/

theorem qiso_thickening [IsNoetherianRing R] (I : Ideal R) :
    (M.map (ObjectProperty.ιOfLE (annihilated_le_supported I))).Qiso := by
  have aux (P : ObjectProperty (Presented R)) (h : P = thickening I 0)
      (le : P ≤ supported I) : (M.map (ObjectProperty.ιOfLE le)).Qiso := by
    subst P
    exact M.qiso_chain_inside _ (thickening_mono I) (thickening_le_supported I)
      (exists_thickening I) (fun n =>
        (M.qiso_inside_iff _).mpr (M.devissage (thickening_devissage I n)))
  exact aux _ (thickening_zero I).symm _

/-- K of modules supported on a closed set is computed on the closed subscheme. -/
theorem qiso_supported [IsNoetherianRing R] {I : Ideal R} {f : R →+* S}
    (q : QuotientBy I f) :
    (M.map (q.pushTo (annihilated_le_supported I))).Qiso :=
  M.qiso_comp q.pushTo_equiv.exact (.ιOfLE (annihilated_le_supported I))
    (M.qiso_of_equiv q.pushTo_equiv) (M.qiso_thickening I)

theorem qiso_supported' [IsNoetherianRing R] {I : Ideal R} {f : R →+* S}
    (q : QuotientBy I f) {P : ObjectProperty (Presented R)}
    (le : annihilated I ≤ P) (e : P = supported I) :
    (M.map (q.pushTo le)).Qiso := by
  subst P
  exact M.qiso_supported q

/-! ## Excision -/

open BG

lemma sm_et {f : R →+* S} (h : f.Etale) : f.Smooth := by
  algebraize [f]
  exact inferInstanceAs (Algebra.Smooth R S)

lemma exact_et {f : R →+* S} (h : f.Etale) : IsExactFn (baseChange f) := by
  let := f.toAlgebra
  have : Module.Flat R S := (sm_et h).flat
  exact isExactFn_baseChange (R := R) (S := S)

lemma away_sq (f : R →+* S) (a : R) :
    (Localization.awayMap f a).comp (toD a) = (toD (f a)).comp f :=
  RingHom.ext fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply, Localization.awayMap,
      IsLocalization.Away.map, toD, IsLocalization.map_eq]

lemma away_et {f : R →+* S} (h : f.Etale) (a : R) :
    (Localization.awayMap f a).Etale :=
  et_cancel (toD_et a) (by rw [away_sq]; exact et_trans h (toD_et _))

lemma nis_g [IsNoetherianRing R] [IsNoetherianRing S]
    {a : R} {f : R →+* S} (h : Nis a f) :
    IsCart (M.gmap (toD a)) (M.gmap f) (M.gmap (Localization.awayMap f a))
      (M.gmap (toD (f a))) := by
  obtain ⟨Q, _, p, ps, pk, qs, qk⟩ := h.shared
  let F := baseChange (toD a)
  let G := baseChange (toD (f a))
  let V := baseChange f
  let W := baseChange (Localization.awayMap f a)
  have hF : IsLoc F := isLoc_baseChange _ (Submonoid.powers a)
  have hG : IsLoc G := isLoc_baseChange _ (Submonoid.powers (f a))
  have hV := exact_et h.et
  have hW := exact_et (away_et h.et a)
  have sq : F ⋙ W = V ⋙ G := by
    unfold F W V G
    rw [← baseChange_comp, away_sq, baseChange_comp]
  let U := (Null G).lift ((Null F).ι ⋙ V) (fun x => by
    change Limits.IsZero ((V ⋙ G).obj x.obj)
    rw [← sq]
    exact hW.map_zero x.property)
  have hU : IsExactFn U := ((IsExactFn.full_ι _).comp hV).lift _ _
  refine M.loc_exc hF hG hU hV hW rfl sq ?_
  -- Compare U via pushforward from the common closed subscheme.
  let P : QuotientBy _ p := ⟨ps, pk⟩
  let B : QuotientBy _ (p.comp f) := ⟨qs, qk⟩
  have eF : Null F = supported (Ideal.span {a}) := null_away _ _
  have eG : Null G = supported (Ideal.span {f a}) := null_away _ _
  have l : annihilated (Ideal.span {a}) ≤ Null F := eF ▸ annihilated_le_supported _
  have m : annihilated (Ideal.span {f a}) ≤ Null G := eG ▸ annihilated_le_supported _
  refine M.qiso_cancel_first (B.exact_pushTo l) hU (M.qiso_supported' B l eF) ?_
  refine M.qiso_iso ?_ (M.qiso_supported' P m eG)
  apply ((Functor.whiskeringRight _ _ _).obj (Null G).ι).preimageIso
  exact (B.base_change_id f P (by rw [Ideal.map_span, Set.image_singleton]) rfl).some.symm

abbrev kmap (f : R →+* S) := M.map (ProjMod.baseChange f)

lemma kmap_comp (g : S →+* T) (f : R →+* S) :
    M.kmap (g.comp f) = M.kmap f ≫ M.kmap g :=
  (congrArg _ (ProjMod.baseChange_comp ..)).trans
    (M.map_comp (ProjMod.isExactFn_baseChange f) (ProjMod.isExactFn_baseChange g))

lemma kmap_id : M.kmap (RingHom.id R) = 𝟙 _ :=
  (congrArg _ ProjMod.baseChange_id).trans (M.map_id _)

lemma nis_k (pd : SmoothPD.{0}) {k : Type} [Field k] {b : k →+* R} (sm : b.Smooth)
    {a : R} {f : R →+* S} (h : Nis a f) :
    IsCart (M.kmap (toD a)) (M.kmap f) (M.kmap (Localization.awayMap f a))
      (M.kmap (toD (f a))) := by
  have smS := sm.comp (sm_et h.et)
  have r := Regular.smooth pd sm
  have s := Regular.smooth pd smS
  have := r.noeth
  have := s.noeth
  have g := M.nis_g h
  refine (isCart_iff_of_cube _ _ _ _
    (M.compare_nat (exact_et (toD_et a))) (M.compare_nat (exact_et h.et))
    (M.compare_nat (exact_et (away_et h.et a))) (M.compare_nat (exact_et (toD_et (f a))))
    ?_ g.comm (M.qiso_compare r)
    (M.qiso_compare (Regular.smooth pd (sm.comp (sm_et (toD_et a)))))
    (M.qiso_compare s)
    (M.qiso_compare (Regular.smooth pd (smS.comp (sm_et (toD_et (f a))))))).mpr g
  change M.kmap _ ≫ M.kmap _ = M.kmap _ ≫ M.kmap _
  rw [← kmap_comp, away_sq, kmap_comp]

/-! ## Number fields -/

open Stable NumberField
open scoped nonZeroDivisors

theorem g_finite (st : StableIso) (R : Type) [CommRing R] [Finite R] [IsReduced R]
    {i : ℤ} (hi : i ≠ 0) (x : (M.G R).H i) : x = 0 := by
  obtain ⟨x, rfl⟩ := (M.qiso_compare (.finite _) i).2 x
  obtain ⟨x, rfl⟩ := (M.tau_bijective st _ hi).2 x
  rw [telGL_vanish R hi x, map_zero, map_zero]

variable (k : Type) [Field k] [NumberField k]

private theorem g_support (st : StableIso)
    (I : Ideal (𝓞 k)) (hn : I ≠ ⊥) {i : ℤ} (hi : i ≠ 0)
    (x : (M.K (supported I).FullSubcategory).H i) :
    x = 0 := by
  let J := I.radical
  have ne : J ≠ ⊥ := (bot_lt_iff_ne_bot.mpr hn).trans_le Ideal.le_radical |>.ne'
  have : Finite (𝓞 k ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient ne
  have : IsReduced (𝓞 k ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp
    (show J.radical ≤ J from le_of_eq (Ideal.radical_idem I))
  have e : supported I = supported J := (supported_radical I).symm
  obtain ⟨y, rfl⟩ := (M.qiso_supported' (.standard J)
    (e ▸ annihilated_le_supported J) e i).2 x
  rw [M.g_finite st _ hi y, map_zero]

private abbrev toFrac := baseChange (algebraMap (𝓞 k) k)

private theorem g_torsion (st : StableIso) {i : ℤ} (hi : i ≠ 0)
    (x : (M.K (Null (toFrac k)).FullSubcategory).H i) : x = 0 := by
  obtain ⟨t, _, y, rfl⟩ := M.union_surj_inside _ (directed_supported (𝓞 k)⁰)
    (fun _ => null_iff_exists_supported k (𝓞 k)⁰) x
  rw [M.g_support k st _ (by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.ne_zero t.property) hi y, map_zero]

theorem gmap_surj (st : StableIso) {i : ℤ} (hi : i < -1) :
    Function.Surjective ((M.gmap (algebraMap (𝓞 k) k)).H i) := fun x =>
  ((M.localization (isLoc_baseChange k (𝓞 k)⁰)).les.right rfl x).mp
    (M.g_torsion k st (by omega) _)

private theorem surj_square {A B C D : Cx} {f : A ⟶ B} {g : C ⟶ D}
    {u : A ⟶ C} {v : B ⟶ D} (e : f ≫ v = u ≫ g)
    {i : ℤ} (a : Function.Surjective (u.H i))
    (b : Function.Injective (v.H i)) (c : Function.Surjective (g.H i)) :
    Function.Surjective (f.H i) := by
  intro x
  obtain ⟨y, hy⟩ := c (v.H i x)
  obtain ⟨z, rfl⟩ := a y
  exact ⟨z, b (by rw [← AddMonoidHom.comp_apply, ← comp_H, e,
    comp_H, AddMonoidHom.comp_apply, hy])⟩

theorem ring_surj (st : StableIso) {i : ℤ} (hi : i < -1) :
    Function.Surjective ((M.ring.map (algebraMap (𝓞 k) k)).H i) :=
  surj_square (M.compare_nat (isLoc_baseChange k (𝓞 k)⁰).exact)
    (M.qiso_compare (.dedekind _) i).2 (M.qiso_compare (.field _) i).1 (M.gmap_surj k st hi)

theorem borel (st : StableIso) (bound : BorelBound) [IsTotallyComplex k]
    (m : ℕ) (hm : 2 ≤ m) :
    Module.Finite ℚ ((M.ring.obj k).H (-(m:ℤ))) ∧
      Module.finrank ℚ ((M.ring.obj k).H (-(m:ℤ))) ≤
        if Even m then 0 else Fintype.card (InfinitePlace k) := by
  obtain ⟨fin, le⟩ := bound k m hm (surj_square (M.ring.tau_nat _)
    (M.tau_bijective st _ (by omega)).2 (M.tau_qiso st k _).1
    (M.ring_surj k st (by omega)))
  let e := (M.tau_qiso st k).equiv (-(m:ℤ))
  let l : _ ≃ₗ[ℚ] _ := { e with map_smul' := map_rat_smul e }
  exact ⟨Module.Finite.equiv l, by rw [← l.finrank_eq]; exact le⟩

/-! ## Two other field facts, immediate from the telescope comparison -/

omit [NumberField k] in
theorem field_union (st : StableIso) {I : Type} [Nonempty I]
    (F : I → Subfield k) (d : Directed (· ≤ ·) F) (e : ⨆ i, F i = ⊤)
    {n : ℤ} (x : (M.ring.obj k).H n) :
    ∃ i y, (M.ring.map (F i).subtype).H n y = x := by
  obtain ⟨z, rfl⟩ := (M.tau_qiso st k n).2 x
  obtain ⟨i, w, rfl⟩ := telGL_union F d e z
  refine ⟨i, (M.ring.tau (F i)).H n w, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← comp_H, ← M.ring.tau_nat,
    comp_H, AddMonoidHom.comp_apply]

omit [NumberField k] in
theorem field_neg_one (st : StableIso) (u : UnitsQiso) :
    Function.Surjective ((M.ring.eta k).H (-1)) := by
  rw [RingKData.eta, RingKData.unitTrace, ← Category.assoc,
    NatTrans.comp_app, comp_H, AddMonoidHom.coe_comp]
  exact (M.tau_qiso st k _).2.comp (units_surj u k)

end ExactKModel
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
