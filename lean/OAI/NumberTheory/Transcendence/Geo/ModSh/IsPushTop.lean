module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.IsPush
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic

/-!
# Stalks of pushforwards along embeddings

For a geometric map `f` between spaces, if `u` exhibits `b` as
the pushforward of `a`, the stalks of `b` vanish (are terminal) outside
the closure of the image, and at a point with pullback neighborhood
basis, `u` induces an isomorphism on stalks.

For closed embeddings these conditions characterize pushforwards.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Geom

open Function Topology TopologicalSpace Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : Geom (TopSite X) (TopSite Y))
  {A : X → Type*} {B : Y → Type*}
  {a : Sheets (S := TopSite X) A} {b : Sheets (S := TopSite Y) B}

abbrev invOpen (V : Opens Y) : Opens X :=
  Opens.comap ⟨f, f.continuous⟩ V

/-- The map induced by `u` on sections over opens of Y. -/
def topSec (u : (f.pullSheets b).Hom a) (V : Opens Y) :
    b.Sec V → a.Sec (f.invOpen V) := fun s ↦
  (u.comp (f.pullSec s)).comp
    ⟨fun _ z ↦ z, fun _ _ _ ↦ TopSite.over_good ..⟩

lemma topSec_apply (u : (f.pullSheets b).Hom a) (V : Opens Y) (s : b.Sec V)
    (x : X) (hx) : f.topSec u V s x hx = u x (s (f x) hx) := rfl

variable {f} {u : (f.pullSheets b).Hom a}

lemma isPush_iff_topSec :
    f.IsPush u ↔ ∀ V, Bijective (f.topSec u V) := by
  rw [isPush_iff_sec]
  refine forall_congr' fun V ↦ ?_
  let i : ((TopSite X).chart (f.invOpen V)).Hom (f.over V) :=
    ⟨fun _ z ↦ z, fun _ _ _ ↦ TopSite.over_good ..⟩
  exact ((i.precomp_bijective (fun _ ↦ bijective_id) a).of_comp_iff' _).symm

lemma IsPush.bijective_topSec (hu : f.IsPush u) (V : Opens Y) :
    Bijective (f.topSec u V) :=
  isPush_iff_topSec.mp hu V

/-- Criterion for equality of germs of pushforward sections. -/
lemma IsPush.eq_iff (hu : f.IsPush u) {U V : Opens Y}
    (s : b.Sec U) (t : b.Sec V)
    (y : Y) (hs : y ∈ U) (ht : y ∈ V) :
    s y ⟨hs⟩ = t y ⟨ht⟩ ↔
      ∃ (W : Opens Y) (_ : y ∈ W) (e : W ≤ U) (e' : W ≤ V),
        ∀ x : X, ∀ hx : f x ∈ W,
          u x (s (f x) ⟨e hx⟩) = u x (t (f x) ⟨e' hx⟩) := by
  constructor
  · intro h
    let e : U ⊓ V ≤ U := inf_le_left
    let e' : U ⊓ V ≤ V := inf_le_right
    obtain ⟨W, hw, i, -, he⟩ := b.local_eq (s.good.res e.hom) (t.good.res e'.hom)
      (p := y) ⟨hs, ht⟩ h
    exact ⟨W, hw.down, i.le.trans e, i.le.trans e', fun x hx ↦
      congrArg (u x) (he (f x) ⟨hx⟩)⟩
  · rintro ⟨W, hy, e, e', h⟩
    have he : s.res e.hom = t.res e'.hom :=
      (hu.bijective_topSec W).injective (by ext x hx; exact h x hx.down)
    exact congrArg (fun q : b.Sec W ↦ q y ⟨hy⟩) he

lemma IsPush.bijective_of_comap (hu : f.IsPush u) (x : X)
    (hx : comap f (𝓝 (f x)) ≤ 𝓝 x) : Bijective (u x) := by
  have H (U : Opens X) (h : x ∈ U) :
      ∃ V : Opens Y, f x ∈ V ∧ f.invOpen V ≤ U := by
    obtain ⟨W, hW, e⟩ := mem_comap.mp (hx (U.isOpen.mem_nhds h))
    obtain ⟨V, e', ho, hv⟩ := mem_nhds_iff.mp hW
    exact ⟨⟨V, ho⟩, hv, fun _ h ↦ e (e' h)⟩
  constructor
  · intro v w he
    obtain ⟨U, hxU, s, rfl⟩ := b.exists_sec v
    obtain ⟨V, hxV, i, rfl, t, rfl⟩ := b.exists_sec_over hxU w
    obtain ⟨Z, hxZ, _, -, he'⟩ := a.local_eq
      (f.topSec u V (s.res i)).good (f.topSec u V t).good hxV he
    obtain ⟨W, hxW, e⟩ := H Z hxZ.down
    let e' : W ⊓ V ≤ V := inf_le_right
    exact (hu.eq_iff s t _ _ _).mpr
      ⟨W ⊓ V, ⟨hxW, hxV.down⟩, e'.trans i.le, e', fun z hz ↦ he' z ⟨e hz.1⟩⟩
  · intro v
    obtain ⟨U, hxU, s, rfl⟩ := a.exists_sec v
    obtain ⟨V, hxV, e⟩ := H U hxU.down

    obtain ⟨t, ht⟩ := (hu.bijective_topSec V).surjective (s.res e.hom)
    exact ⟨t (f x) ⟨hxV⟩, congrArg (fun s : a.Sec _ ↦ s x ⟨hxV⟩) ht⟩

lemma IsPush.bijective_of_isInducing (hu : f.IsPush u) (hf : IsInducing f)
    (x : X) : Bijective (u x) :=
  hu.bijective_of_comap x (hf.nhds_eq_comap x).ge

lemma IsPush.unique (hu : f.IsPush u) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Nonempty (Unique (B y)) := by
  let W : Opens Y := ⟨(closure (Set.range f))ᶜ, isClosed_closure.isOpen_compl⟩
  have hy' : y ∈ W := hy
  have hb (x : X) (h : f x ∈ W) : False := h (subset_closure ⟨x, rfl⟩)
  let t : a.Sec (f.invOpen W) := a.mkSec (fun x hx ↦ (hb x hx.down).elim)
    (a.locality fun x hx ↦ (hb x hx.down).elim)
  obtain ⟨s, -⟩ := (hu.bijective_topSec W).surjective t
  refine ⟨{ default := s y ⟨hy'⟩, uniq := ?_ }⟩
  intro z
  obtain ⟨V, hyV, r, rfl⟩ := b.exists_sec z
  exact (hu.eq_iff r s _ _ _).mpr
    ⟨V ⊓ W, ⟨hyV.down, hy'⟩, inf_le_left, inf_le_right,
      fun x hx ↦ (hb x hx.2).elim⟩

lemma IsPush.subsingleton (hu : f.IsPush u) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Subsingleton (B y) := by
  obtain ⟨_⟩ := hu.unique hy
  infer_instance

lemma counit_bijective (hf : IsInducing f) (a : Sheets (S := TopSite X) A) (x : X) :
    Bijective (f.counit a x) :=
  (f.isPush_counit a).bijective_of_isInducing hf x

lemma subsingleton_push (f : Geom (TopSite X) (TopSite Y))
    (a : Sheets (S := TopSite X) A) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Subsingleton (f.Push a y) :=
  (f.isPush_counit a).subsingleton hy

lemma isPush_iff_closed (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    f.IsPush u ↔ (∀ x, Bijective (u x)) ∧
      ∀ y ∉ Set.range f, Nonempty (Unique (B y)) := by
  refine ⟨fun h ↦ ⟨h.bijective_of_isInducing hf,
    fun _ hy ↦ h.unique (by rwa [hc.closure_eq])⟩, ?_⟩
  rintro ⟨hb, hs⟩ y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [← (counit_bijective hf a x).of_comp_iff']
    have he : f.counit a x ∘ f.transpose u (f x) = u x :=
      funext (f.counit_transpose u x)
    rw [he]
    exact hb x
  · obtain ⟨_⟩ := hs y hy
    have := f.subsingleton_push a (y := y) (by rwa [hc.closure_eq])
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩

lemma isPush_iff_closed_of_nonempty [∀ y, Nonempty (B y)]
    (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    f.IsPush u ↔ (∀ x, Bijective (u x)) ∧ ∀ y ∉ Set.range f, Subsingleton (B y) := by
  rw [isPush_iff_closed hf hc]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  exact ⟨by rintro ⟨_⟩; infer_instance, fun _ ↦
    ⟨{ default := Classical.ofNonempty, uniq := fun _ ↦ Subsingleton.elim _ _ }⟩⟩

end OAI.NumberTheory.Transcendence.Geom
