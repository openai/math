module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Zone
public import OAI.NumberTheory.Transcendence.Geo.Cx.Shift
public import OAI.NumberTheory.Transcendence.Geo.Betti.Admission

/-!
# Local-to-global for zone cochains

* A criterion to recognize global sections of a flabby complex,
  and use its local-to-global consequences.
* Flabbiness / gluing for zones.
* Comparison for embeddings.
-/

@[expose] public section
noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Transcendence.Betti

variable {X : Type} [TopologicalSpace X]

/-- A criterion for a complex E with evaluations at points to realize
sections of a bounded below complex with flabby terms. -/
structure FlabbyCx {E : Cx} {L : X → Cx} (p : ∀ x, E ⟶ₖ L x) : Prop where
  bound : ∃ b, E.IsGE b
  surj (x : X) (i : ℤ) : Function.Surjective ((p x).f i)
  detect {i} {a b : E.E i} : (∀ x, (p x).f i a = (p x).f i b) → a = b
  openEq {i} {a b : E.E i} {x} : (p x).f i a = (p x).f i b →
    ∀ᶠ y in 𝓝 x, (p y).f i a = (p y).f i b
  patch {i} (s : ∀ x, (L x).E i) {U : Set X} : IsOpen U →
    (∀ x ∈ U, ∃ a, ∀ᶠ y in 𝓝 x, (p y).f i a = s y) →
    ∃ a, ∀ y ∈ U, (p y).f i a = s y

namespace FlabbyCx

variable {E : Cx} {L : X → Cx} {F : Cx} {M : X → Cx}
  {p : ∀ x, E ⟶ₖ L x} {q : ∀ x, F ⟶ₖ M x} {i : ℤ}
  (h : FlabbyCx p) (k : FlabbyCx q)

include h

lemma shift (n : ℤ) : FlabbyCx (fun x => (p x).shift n) where
  bound := h.bound.imp' (·-n) (fun _ hb => hb.shift _)
  surj x i := h.surj x (i+n)
  detect {i} := h.detect (i := i+n)
  openEq {i} := h.openEq (i := i+n)
  patch {i} := h.patch (i := i+n)

def sheet (i : ℤ) : SheetGerms (fun x => (L x).E i) where
  RegAt x s := ∃ a : E.E i, ∀ᶠ y in 𝓝 x, (p y).f i a = s y
  congr := by
    rintro x s t ⟨a,ha⟩ e
    exact ⟨a, (ha.and e).mono fun _ h => h.1.trans h.2⟩
  eventually := by
    rintro x s ⟨a,ha⟩
    exact ha.eventually_nhds.mono fun _ hb => ⟨a,hb⟩
  exists_regAt {x} v := by
    obtain ⟨a,rfl⟩ := h.surj x i v
    exact ⟨_, ⟨a, Eventually.of_forall (fun _ => rfl)⟩, rfl⟩
  local_eq := by
    rintro x s t ⟨a,ha⟩ ⟨b,hb⟩ e
    rw [← ha.self_of_nhds, ← hb.self_of_nhds] at e
    filter_upwards [ha,hb,h.openEq e]; grind

lemma reg {x : X} {s} :
    (h.sheet i).sheets.RegAt x s ↔ ∃ a, ∀ᶠ y in 𝓝 x, (p y).f i a = s y :=
  (h.sheet i).regAt_sheets

include k in
lemma term_map {j : ℤ} (f : E.E i → F.E j) (g : ∀ x, (L x).E i → (M x).E j)
    (e : ∀ x a, g x ((p x).f i a) = (q x).f j (f a)) :
    (h.sheet i).sheets.Map (k.sheet j).sheets g := by
  apply Sheets.map_of_regAt
  simp only [reg]
  rintro x s ⟨a,ha⟩
  exact ⟨f a, ha.mono fun _ eq => by rw [← e,eq]⟩

def sh : CxSh (TopSite X) where
  stalk := L
  sheets i := (h.sheet i).sheets
  additive i := {
    zero := Sheets.global_of_regAt fun _ => h.reg.mpr
      ⟨0, Eventually.of_forall fun _ => map_zero _⟩
    add := Sheets.map₂_of_regAt (by
      simp only [reg]
      rintro x s t ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,(ha.and hb).mono fun _ e => by rw [map_add,e.1,e.2]⟩)
    neg := h.term_map h Neg.neg _ (fun _ _ => (map_neg _ _).symm)
  }
  d_map t := h.term_map h (E.d t) _ (fun x => (p x).comm t)

lemma global (a : E.E i) : (h.sh.sheets i).Global (fun x => (p x).f i a) :=
  Sheets.global_of_regAt fun _ => h.reg.mpr ⟨a, Eventually.of_forall fun _ => rfl⟩

lemma bounded : h.sh.BoundedBelow := by
  obtain ⟨b,hb⟩ := h.bound
  refine ⟨b,fun x i hi => ?_⟩
  have := hb i hi
  exact (h.surj x i).subsingleton

lemma flabby : h.sh.Flabby := fun _ => Sheets.flabby_of_regOn fun _ ho s hs =>
  let ⟨a,ha⟩ := h.patch s ho fun _ hx => h.reg.mp (hs hx)
  ⟨_,h.global a,ha⟩

def toSec : E ⟶ₖ h.sh.globalCx :=
  h.sh.toSection _ (fun x _ => p x) (fun _ a => Sheets.map_from_const fun _ => h.global a)

lemma qiso_toSec : h.toSec.Qiso := by
  refine h.toSec.qiso_of_bijective fun i => ⟨fun _ _ e => h.detect fun x =>
    congrArg ((h.sh.gEval x).f i) e, ?_⟩
  intro s
  obtain ⟨a,ha⟩ := h.patch _ isOpen_univ fun x _ =>
    h.reg.mp ((CxSh.global_gEval s).regAt x)
  exact ⟨a,CxSh.section_ext fun x _ => ha x trivial⟩

lemma eval_toSec (x : X) (a : E.H i) :
    (h.sh.gEval x).H i (h.toSec.H i a) = (p x).H i a := by
  rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H]; rfl

lemma H_ext (low : ∀ x, ∀ j < i, Subsingleton ((L x).H j))
    {a b : E.H i} (e : ∀ x, (p x).H i a = (p x).H i b) : a = b :=
  (h.qiso_toSec i).1 <| h.flabby.patchable.global_H_ext .opens
    h.bounded low fun x => by rw [eval_toSec,eval_toSec,e x]

lemma H_exists (low : ∀ x, ∀ j < i, Subsingleton ((L x).H j))
    (c : ∀ x, (L x).H i)
    (loc : ∀ x, ∃ a, ∀ᶠ y in 𝓝 x,
      (L y).Cycle ((p y).f i a) ∧ (L y).cl ((p y).f i a) = c y) :
    ∃ a, ∀ x, (p x).H i a = c x := by
  obtain ⟨s,hs⟩ := h.flabby.patchable.global_H_exists .opens
    h.bounded low c (fun x =>
      let ⟨a,ha⟩ := loc x
      ⟨_,ha,_,(h.global a).on _,fun _ hy => hy⟩)
  obtain ⟨a,rfl⟩ := (h.qiso_toSec i).2 s
  exact ⟨a,fun x => (h.eval_toSec x a).symm.trans (hs x)⟩

include k in
lemma qiso (f : E ⟶ₖ F) (g : ∀ x, L x ⟶ₖ M x)
    (e : ∀ x i a, (g x).f i ((p x).f i a) = (q x).f i (f.f i a))
    (loc : ∀ x, (g x).Qiso) : f.Qiso := by
  let u : h.sh.Hom k.sh :=
    ⟨g,fun i => h.term_map k (f.f i) _ (fun x => e x i)⟩
  refine k.qiso_toSec.cancel_left ?_
  have he : k.toSec.comp f = u.onGlobal.comp h.toSec :=
    Cx.Hom.ext fun i a => CxSh.section_ext fun x _ => (e x i a).symm
  rw [he]
  exact (h.flabby.global_qiso k.flabby h.bounded k.bounded (u := u) loc).comp h.qiso_toSec

end FlabbyCx

namespace Zone

open TopologicalSpace

variable {Y : Type} [TopologicalSpace Y] {A : Type} [AddCommGroup A]
  {i : ℤ} {a b : (cochain A X).E i} {S T : Set X}

lemma germ_eq_eventually {x : X} (h : (germ x).f i a = (germ x).f i b) :
    ∀ᶠ y in 𝓝 x, (germ y).f i a = (germ y).f i b :=
  ((Test.global_germ (X := Test.all X) a).regAt x).eventuallyEq
    ((Test.global_germ (X := Test.all X) b).regAt x) h

lemma isOpen_germ_eq (a b : (cochain A X).E i) :
    IsOpen {x | (germ x).f i a = (germ x).f i b} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => germ_eq_eventually hx

lemma isOpen_germ_zero (a : (cochain A X).E i) :
    IsOpen {x | (germ x).f i a = 0} := by simpa using isOpen_germ_eq a 0

lemma Van.exists_open (ha : Van S a) :
    ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ Van U a :=
  ⟨_,isOpen_germ_zero a,fun _ => ha _,fun _ h => h⟩

section Glue

variable [MetrizableSpace X]

lemma patch {U : Set Y} (f : C(Y, X)) (hf : IsEmbedding f)
    (s : ∀ y, (stalk A (f y)).E i)
    (loc : ∀ y ∈ U, ∃ a, ∀ᶠ z in 𝓝 y, z ∈ U → (germ (f z)).f i a = s z) :
    ∃ a, ∀ y ∈ U, (germ (f y)).f i a = s y := by
  let g : C(U, X) := ⟨_,f.continuous.comp continuous_subtype_val⟩
  obtain ⟨a,ha⟩ := Test.exists_germ_pull (X := Test.all X) g
    (hf.comp .subtypeVal) (s := fun y => s y)
    (Sheets.global_of_regAt fun y => Sheets.regAt_pull_iff.mpr (by
      obtain ⟨a,ha⟩ := loc y y.2
      refine ⟨_,(Test.global_germ a).regAt _,?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually ha] with z hz
      exact hz z.2))
  exact ⟨a,fun y hy => ha ⟨y,hy⟩⟩

lemma glue_of_local
    (ha : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ T → (germ y).f i a = (germ y).f i b)
    (hb : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ S → (germ y).f i a = (germ y).f i b) :
    ∃ c, (∀ x ∈ S, (germ x).f i c = (germ x).f i a) ∧
      (∀ x ∈ T, (germ x).f i c = (germ x).f i b) := by
  classical
  let s (x : X) := if x ∈ S then (germ x).f i a else (germ x).f i b
  have hS x (hx : x ∈ S) : s x = (germ x).f i a := ite_eq_left hx
  have hT x (hx : x ∈ T) : s x = (germ x).f i b :=
    if h : x ∈ S then (hS x h).trans ((ha x h).self_of_nhds hx) else ite_eq_right h
  obtain ⟨c,hc⟩ := patch (U := S ∪ T) (.id X) .id s (by
    rintro x (hx | hx)
    · refine ⟨a,(ha x hx).mono fun y hy h => h.elim
        (fun z => (hS y z).symm) (fun z => (hy z).trans (hT y z).symm)⟩
    · refine ⟨b,(hb x hx).mono fun y hy h => h.elim
        (fun z => ((hS y z).trans (hy z)).symm) (fun z => (hT y z).symm)⟩)
  exact ⟨c,fun x h => (hc x (.inl h)).trans (hS x h),
    fun x h => (hc x (.inr h)).trans (hT x h)⟩

lemma glue (h : (IsOpen S ∧ IsOpen T) ∨ (IsClosed S ∧ IsClosed T))
    (e : ∀ x ∈ S ∩ T, (germ x).f i a = (germ x).f i b) :
    ∃ c, (∀ x ∈ S, (germ x).f i c = (germ x).f i a) ∧
      (∀ x ∈ T, (germ x).f i c = (germ x).f i b) := by
  rcases h with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · apply glue_of_local
    · intro x hx
      filter_upwards [hs.mem_nhds hx] using fun y hy h => e y ⟨hy,h⟩
    · intro x hx
      filter_upwards [ht.mem_nhds hx] using fun y hy h => e y ⟨h,hy⟩
  · apply glue_of_local
    · intro x hx
      by_cases h : x ∈ T
      · exact (germ_eq_eventually (e x ⟨hx,h⟩)).mono fun _ z _ => z
      · filter_upwards [ht.isOpen_compl.mem_nhds h] using fun _ hy z => (hy z).elim
    · intro x hx
      by_cases h : x ∈ S
      · exact (germ_eq_eventually (e x ⟨h,hx⟩)).mono fun _ z _ => z
      · filter_upwards [hs.isOpen_compl.mem_nhds h] using fun _ hy z => (hy z).elim

lemma glue_zero (h : (IsOpen S ∧ IsOpen T) ∨ (IsClosed S ∧ IsClosed T))
    (e : Van (S ∩ T) a) :
    ∃ b, Van T b ∧ ∀ x ∈ S, (germ x).f i b = (germ x).f i a := by
  obtain ⟨b,hb,hb'⟩ := glue h fun x hx => (e x hx).trans (map_zero _).symm
  exact ⟨b,fun x hx => (hb' x hx).trans (map_zero _),hb⟩

lemma relax_surj_glue {r r' : Zone X} (h : r ≤ r') (k : r'.dom ∩ r.bd ⊆ r'.bd)
    (g : (IsOpen r'.dom ∧ IsOpen r.bd) ∨ (IsClosed r'.dom ∧ IsClosed r.bd)) :
    Function.Surjective ((relax (A := A) h).f i) := by
  intro u
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  obtain ⟨b,hb,e⟩ := glue_zero g (ha.mono k)
  exact ⟨elt _ _ hb, by rw [relax_elt,elt_eq]; exact e⟩

end Glue

lemma at_eventually {r : Zone X} {u v : (cx A r).E i} {x} {hx : x ∈ r.dom}
    (h : (atPt hx).f i u = (atPt hx).f i v) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ r.dom, (atPt hy).f i u = (atPt hy).f i v := by
  obtain ⟨a,_,rfl⟩ := elt_surj u
  obtain ⟨b,_,rfl⟩ := elt_surj v
  rw [atPt_elt, atPt_elt] at h
  exact (germ_eq_eventually h).mono fun _ hy _ => hy

lemma flabby_ord [MetrizableSpace X] (f : C(Y, X)) (hf : IsEmbedding f)
    (into : ∀ y, f y ∈ S) (onto : S ⊆ range f) :
    FlabbyCx (fun y => atPt (r := ord S) (A := A) (into y)) where
  bound := ⟨0, isGE⟩
  surj y i v := by
    obtain ⟨a,rfl⟩ := Test.surjective_germ (X := Test.all X) v
    exact ⟨elt _ a Van.empty,rfl⟩
  detect h := at_ext fun x hx => by
    obtain ⟨y,rfl⟩ := onto hx
    exact h y
  openEq e := (f.continuous.continuousAt.eventually (at_eventually e)).mono fun _ h => h _
  patch s _ _ hs := by
    obtain ⟨a,ha⟩ := patch f hf s (fun y hy => by
      obtain ⟨u,h⟩ := hs y hy
      obtain ⟨a,_,rfl⟩ := elt_surj u
      exact ⟨a,h.mono fun _ e _ => e⟩)
    exact ⟨elt _ a Van.empty,ha⟩

/-! ### Restriction to subspaces -/

lemma qiso_stalkPull (f : C(Y, X)) (hX : BettiRegular X) (hY : BettiRegular Y)
    (y : Y) : (stalkPull (A := A) f y).Qiso :=
  hY.good.local_test.qiso_stalkMap hX.good.local_test (test f) y

variable {U : Set Y}

lemma qiso_ord (f : C(Y, X)) (h : MapsTo f U S) (hf : IsEmbedding f) (hs : S ⊆ f '' U)
    (hX : BettiRegular X) (hY : BettiRegular Y) :
    (pullZ (A := A) f (pre_ord h)).Qiso := by
  have := hX.metrizable
  have := hY.metrizable
  let g : C(U, Y) := ⟨_,continuous_subtype_val⟩
  have i := flabby_ord (A := A) g .subtypeVal (fun y => y.2)
    (fun y hy => ⟨⟨y,hy⟩,rfl⟩)
  have j := flabby_ord (A := A) (f.comp g) (hf.comp .subtypeVal) (fun y => h y.2)
    (fun _ hx => by obtain ⟨y,hy,rfl⟩ := hs hx; exact ⟨⟨y,hy⟩,rfl⟩)
  exact j.qiso i _ (fun y => stalkPull f y)
    (fun _ _ a => (at_pullZ _ _ _ a).symm) (fun _ => qiso_stalkPull f hX hY _)

lemma qiso_pullZ_emb {r : Zone X} {s : Zone Y} (f : C(Y, X)) (h : pre f r ≤ s)
    (hf : IsEmbedding f) (hd : r.dom ⊆ f '' s.dom) (hb : r.bd ⊆ f '' s.bd)
    (hX : BettiRegular X) (hY : BettiRegular Y) :
    (pullZ (A := A) f h).Qiso :=
  pullZ_qiso f h (qiso_ord f h.1 hf hd hX hY) (qiso_ord f h.2 hf hb hX hY)

/-! ### Open embeddings -/

lemma bijective_stalkPull (f : C(Y, X)) (hf : IsOpenEmbedding f) (y : Y) :
    Function.Bijective ((stalkPull (A := A) f y).f i) :=
  (Test.reflects_all (test f)).bijective_stalkMap hf y

variable {r : Zone X} {s : Zone Y}

lemma injective_pullZ_open (f : C(Y, X)) (h : pre f r ≤ s) (hf : IsOpenEmbedding f)
    (hi : r.dom ⊆ (f '' s.dom) ∪ r.bd) :
    Function.Injective ((pullZ (A := A) f h).f i) := by
  intro u v e
  apply at_ext
  intro x hx
  rcases hi hx with ⟨y,hy,rfl⟩ | hb
  · apply (bijective_stalkPull f hf y).1
    rw [← at_pullZ f h hy,e,at_pullZ]
  · rw [atPt_bd hb,atPt_bd hb]

lemma van_image_of_pull (f : C(Y, X)) (hf : IsOpenEmbedding f)
    (ha : Van U ((pull A f).f i a)) :
    Van (f '' U) a := by
  rintro _ ⟨y,hy,rfl⟩
  apply (bijective_stalkPull f hf y).1
  rw [← germ_pull,map_zero]
  exact ha y hy

lemma surjective_pullZ_open (f : C(Y, X)) (h : pre f r ≤ s) (hf : IsOpenEmbedding f)
    (hs : r.bd ⊆ f '' s.bd) :
    Function.Surjective ((pullZ (A := A) f h).f i) := by
  intro u
  obtain ⟨b,hb,rfl⟩ := elt_surj u
  obtain ⟨a,rfl⟩ := pull_surjective f hf.isEmbedding.injective b
  exact ⟨elt _ _ ((van_image_of_pull f hf hb).mono hs),pullZ_elt _ _ _⟩

lemma qiso_pullZ_open (f : C(Y, X)) (h : pre f r ≤ s) (hf : IsOpenEmbedding f)
    (hd : r.dom ⊆ f '' s.dom) (hb : r.bd ⊆ f '' s.bd) :
    (pullZ (A := A) f h).Qiso :=
  Cx.Hom.qiso_of_bijective _ fun _ =>
    ⟨injective_pullZ_open f h hf (hd.trans subset_union_left), surjective_pullZ_open f h hf hb⟩

section Excise

variable [MetrizableSpace X] (f : C(Y, X)) (h : pre f r ≤ s)
  (hs : (f '' s.dom) ∩ r.bd ⊆ f '' s.bd)
  (gl : (IsOpen (f '' s.dom) ∧ IsOpen r.bd) ∨ (IsClosed (f '' s.dom) ∧ IsClosed r.bd))

include hs gl

lemma surjective_excise (hf : IsOpenEmbedding f) :
    Function.Surjective ((pullZ (A := A) f h).f i) := by
  intro u
  obtain ⟨b,hb,rfl⟩ := elt_surj u
  obtain ⟨a,rfl⟩ := pull_surjective f hf.isEmbedding.injective b
  obtain ⟨b,hb',e⟩ := glue_zero gl ((van_image_of_pull f hf hb).mono hs)
  refine ⟨elt _ _ hb', ?_⟩
  rw [pullZ_elt,elt_eq]
  intro y hy
  rw [germ_pull,germ_pull,e _ (mem_image_of_mem _ hy)]

lemma qiso_excise_open (hf : IsOpenEmbedding f) (hi : r.dom ⊆ (f '' s.dom) ∪ r.bd) :
    (pullZ (A := A) f h).Qiso :=
  Cx.Hom.qiso_of_bijective _ fun _ =>
    ⟨injective_pullZ_open f h hf hi,surjective_excise f h hs gl hf⟩

omit [MetrizableSpace X] in
lemma qiso_excise (hf : IsEmbedding f) (hi : r.dom ⊆ (f '' s.dom) ∪ r.bd)
    (hX : BettiRegular X) (hY : BettiRegular Y) :
    (pullZ (A := A) f h).Qiso := by
  have := hX.metrizable
  let t : Zone X := ⟨f '' s.dom, f '' s.bd, image_mono s.sub⟩
  have rt : r ≤ t := ⟨image_subset_iff.mpr h.1,image_subset_iff.mpr h.2⟩
  have ts : pre f t ≤ s := ⟨subset_preimage_image _ _,subset_preimage_image _ _⟩
  rw [← pullZ_relax rt f ts]
  exact (qiso_pullZ_emb f ts hf Subset.rfl Subset.rfl hX hY).comp
    (Cx.Hom.qiso_of_bijective _ fun _ => ⟨relax_inj rt hi, relax_surj_glue rt hs gl⟩)

end Excise

/-! ### Comparison morphism -/

lemma qiso_toAll : (toAll A X).Qiso := by
  refine Test.subdivides_all.qiso (toAll A X) (fun _ => toAll_surj) (fun i a => ?_)
  erw [toAll_apply, elt_eq_zero]
  constructor
  · intro h x
    obtain ⟨U,u⟩ := Test.germ_zero.mp (h x trivial)
    exact ⟨U,U.isOpen,u⟩
  · intro h x _
    obtain ⟨U,op,u⟩ := h x
    exact Test.germ_zero.mpr ⟨⟨U,op⟩,u⟩

/-! ### Zone stalks -/

/-- Flabby over active part, evaluated at "stalk zones", in which
only the boundary and a single activation remain. Assumes open boundary. -/
lemma flabby_active [MetrizableSpace X] (r : Zone X) (hb : IsOpen r.bd)
    (f : C(Y, X)) (hf : IsEmbedding f) (onto : r.dom ⊆ range f ∪ r.bd)
    (pt : Y → Zone X) (le : ∀ y, r ≤ pt y) (same : ∀ y, r.bd ⊆ (pt y).bd)
    (mem : ∀ y, f y ∈ (pt y).dom) (one : ∀ y, (pt y).dom ⊆ insert (f y) r.bd) :
    FlabbyCx (fun y => relax (A := A) (le y)) := by
  have at_inj y i :
      Function.Injective ((atPt (A := A) (mem y)).f i) := by
    intro u v e
    refine at_ext fun x hx => ?_
    rcases one y hx with e'|h
    · have : x = f y := e'
      subst x
      exact e
    · rw [atPt_bd (same y h), atPt_bd (same y h)]
  refine ⟨⟨0,isGE⟩, fun y _ => relax_surj _ (same y), ?_, ?_, ?_⟩
  · intro i u v e
    refine at_ext fun x hx => ?_
    rcases onto hx with ⟨y,rfl⟩|h
    · rw [← at_relax (le y) (mem y), ← at_relax (le y) (mem y), e y]
    · rw [atPt_bd h,atPt_bd h]
  · intro i u v y e
    have he := congrArg ((atPt (mem y)).f i) e
    rw [at_relax, at_relax] at he
    filter_upwards [f.continuous.continuousAt.eventually (at_eventually he)] with z hz
    apply at_inj
    rw [at_relax, at_relax]
    exact hz _
  · intro i t U _ loc
    obtain ⟨a,ha⟩ := patch f hf (U := U) (fun y => (atPt (mem y)).f i (t y)) (by
      intro y hy
      obtain ⟨u,hu⟩ := loc y hy
      obtain ⟨a,_,rfl⟩ := elt_surj u
      exact ⟨a,hu.mono fun z hz _ => by rw [← hz, at_relax, atPt_elt]⟩)
    have compat : ∀ x ∈ f '' U, ∀ᶠ z in 𝓝 x, z ∈ r.bd → (germ z).f i a = (germ z).f i 0 := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨b,hb',e⟩ := elt_surj (t y)
      have eq := ha y hy
      rw [← e, atPt_elt] at eq
      exact (germ_eq_eventually eq).mono fun z hz hz' =>
        hz.trans ((hb' z (same y hz')).trans (map_zero _).symm)
    obtain ⟨b,e,van⟩ := glue_of_local compat (fun x hx =>
      (hb.eventually_mem hx).mono fun y hy hy' => (compat y hy').self_of_nhds hy)
    refine ⟨elt _ b (fun x hx => (van x hx).trans (map_zero _)),fun y hy => at_inj y i ?_⟩
    erw [at_relax, atPt_elt, e _ (mem_image_of_mem _ hy), ha y hy]

lemma flabby_ord_singleton [MetrizableSpace X] (S : Set X) :
    FlabbyCx (fun x : S => relax (A := A) (ord_le_ord (singleton_subset_iff.mpr x.property))) :=
  flabby_active (ord S) isOpen_empty
    ⟨_, continuous_subtype_val⟩ .subtypeVal (fun x hx => .inl ⟨⟨x,hx⟩,rfl⟩)
    _ _ (fun _ => Subset.rfl) (fun _ => rfl) (fun _ _ h => .inl h)

/-- Zone of sections supported on S, known along T. -/
@[simps!] def suppAt (S T : Set X) : Zone X := ⟨Sᶜ ∪ T, Sᶜ, subset_union_left⟩

omit [TopologicalSpace X] in
lemma le_suppAt (S T : Set X) : supp S ≤ suppAt S T :=
  ⟨subset_univ _,Subset.rfl⟩

lemma flabby_supp [MetrizableSpace X] (hs : IsClosed S) :
    FlabbyCx (fun x : S => relax (A := A) (le_suppAt S {x.1})) := by
  refine flabby_active (supp S) hs.isOpen_compl ⟨_, continuous_subtype_val⟩ .subtypeVal ?_
    _ _ (fun _ => Subset.rfl) (fun _ => .inr rfl) (fun _ _ h => h.symm)
  intro x _
  exact (em (x ∈ S)).imp (fun hx => ⟨⟨x,hx⟩,rfl⟩) id

/-! ### Continuity -/

variable {K : Type} [Ring K] {r' : Zone X}

lemma cycle_elt (ha : Van r.bd a) :
    (cx A r).Cycle (elt r a ha) ↔ Van r.dom ((cochain A X).d rfl a) :=
  elt_eq_zero _

/-- Classes extend to neighborhoods. -/
lemma extends_zone (x : H K r i) :
    ∃ D B : Set X, IsOpen D ∧ IsOpen B ∧ r.dom ⊆ D ∧ r.bd ⊆ B ∧
      ∀ (q : Zone X) (h : q ≤ r), q.dom ⊆ D → q.bd ⊆ B → ∃ y, relaxH h y = x := by
  obtain ⟨u,hu,rfl⟩ := Cx.cl_surj x
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  obtain ⟨B,opB,hB,hb⟩ := ha.exists_open
  obtain ⟨D,opD,hD,hd⟩ := ((cycle_elt _).mp hu).exists_open
  refine ⟨D,B,opD,opB,hD,hB,fun q h d b =>
    ⟨Cx.cl _ (elt q _ (hb.mono b)),?_⟩⟩
  rw [relaxH_apply,Cx.Hom.H_cl _ ((cycle_elt _).mpr (hd.mono d)),relax_elt]

/-- Equality spreads to neighborhoods. -/
lemma dies_zone (le : r' ≤ r) (x : H K r' i) (hx : relaxH le x = 0) :
    ∃ D B : Set X, IsOpen D ∧ IsOpen B ∧ r.dom ⊆ D ∧ r.bd ⊆ B ∧
      ∀ (q : Zone X) (h : r' ≤ q), q.dom ⊆ D → q.bd ⊆ B → relaxH h x = 0 := by
  obtain ⟨u,hu,rfl⟩ := Cx.cl_surj x
  obtain ⟨a,ha,rfl⟩ := elt_surj u
  rw [relaxH_apply,Cx.Hom.H_cl _ hu,Cx.cl_eq_zero (hu.map _),relax_elt] at hx
  obtain ⟨v,hv⟩ := hx
  obtain ⟨b,hb,rfl⟩ := elt_surj v
  rw [d_elt,elt_eq] at hv
  obtain ⟨B,opB,hB,h⟩ := hb.exists_open
  refine ⟨_,B,isOpen_germ_eq _ _,opB,fun _ => hv _,hB,?_⟩
  intro q le d bd
  rw [relaxH_apply,Cx.Hom.H_cl _ hu,Cx.cl_eq_zero (hu.map _),relax_elt]
  exact ⟨elt q _ (h.mono bd), by rw [d_elt,elt_eq]; exact fun _ hx => d hx⟩

end Zone
end OAI.NumberTheory.Transcendence.Betti
