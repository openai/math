module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Push
public import OAI.NumberTheory.Transcendence.Geo.ModSh.IsPushTop
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap

/-! # Topological pushforward tests for rings and modules -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function Topology TopologicalSpace Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
  {M : ModSh R} {N : ModSh S}
  {f : C(X, Y)}
  {φ : RingSh.Map (TopSite.map f) S R}
  {u : ModSh.Map φ N M}

namespace ModSh.Map

lemma isPush_iff_app :
    u.IsPush ↔ ∀ V, Bijective (u.app V) :=
  Geom.isPush_iff_topSec (u := u.toSheets)

lemma IsPush.bijective_app (h : u.IsPush) (V : Opens Y) :
    Bijective (u.app V) := isPush_iff_app.mp h V

lemma IsPush.bijective_of_isInducing (h : u.IsPush) (hf : IsInducing f) (x : X) :
    Bijective (u x) :=
  h.toSheets.bijective_of_isInducing hf x

lemma IsPush.bijective_of_comap (h : u.IsPush) (x : X)
    (hx : comap f (𝓝 (f x)) ≤ 𝓝 x) : Bijective (u x) :=
  h.toSheets.bijective_of_comap x hx

lemma IsPush.subsingleton (h : u.IsPush) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Subsingleton (N y) :=
  h.toSheets.subsingleton hy

lemma isPush_iff_closed (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    u.IsPush ↔ (∀ x, Bijective (u x)) ∧ ∀ y ∉ Set.range f, Subsingleton (N y) :=
  Geom.isPush_iff_closed_of_nonempty (u := u.toSheets) hf hc

lemma isPush_iff_isClosedEmbedding (hf : IsClosedEmbedding f) :
    u.IsPush ↔ (∀ x, Bijective (u x)) ∧ ∀ y ∉ Set.range f, Subsingleton (N y) :=
  isPush_iff_closed hf.isInducing hf.isClosed_range

end ModSh.Map

namespace RingSh.Map

lemma isPush_iff_app :
    φ.IsPush ↔ ∀ V, Bijective (φ.app V) :=
  Geom.isPush_iff_topSec (u := φ.toSheets)

lemma IsPush.bijective_app (h : φ.IsPush) (V : Opens Y) :
    Bijective (φ.app V) := isPush_iff_app.mp h V

lemma IsPush.bijective_of_isInducing (h : φ.IsPush) (hf : IsInducing f) (x : X) :
    Bijective (φ x) :=
  h.toSheets.bijective_of_isInducing hf x

lemma IsPush.bijective_of_comap (h : φ.IsPush) (x : X)
    (hx : comap f (𝓝 (f x)) ≤ 𝓝 x) : Bijective (φ x) :=
  h.toSheets.bijective_of_comap x hx

lemma IsPush.subsingleton (h : φ.IsPush) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Subsingleton (S y) :=
  h.toSheets.subsingleton hy

lemma isPush_iff_closed (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    φ.IsPush ↔ (∀ x, Bijective (φ x)) ∧ ∀ y ∉ Set.range f, Subsingleton (S y) :=
  Geom.isPush_iff_closed_of_nonempty (u := φ.toSheets) hf hc

lemma isPush_iff_isClosedEmbedding (hf : IsClosedEmbedding f) :
    φ.IsPush ↔ (∀ x, Bijective (φ x)) ∧ ∀ y ∉ Set.range f, Subsingleton (S y) :=
  isPush_iff_closed hf.isInducing hf.isClosed_range

end RingSh.Map

/-! ## Testing on a basis -/

lemma Sheets.Hom.bijective_of_basis
    {A : X → Type*} {B : X → Type*}
    {a : Sheets (S := TopSite X) A} {b : Sheets (S := TopSite X) B}
    (g : a.Hom b) (x : X)
    (h : ∀ U : Opens X, x ∈ U →
      ∃ V ≤ U, x ∈ V ∧ Bijective (fun s : a.Sec V ↦ g.comp s)) :
    Bijective (g x) := by
  constructor
  · intro v w he
    obtain ⟨U, hxU, s, rfl⟩ := a.exists_sec v
    obtain ⟨V, hxV, i, rfl, t, rfl⟩ := a.exists_sec_over hxU w
    obtain ⟨W, hxW, j, -, e⟩ := b.local_eq (g.comp (s.res i)).good (g.comp t).good hxV he
    obtain ⟨Z, hk, hxZ, hb⟩ := h W hxW.down
    have : ((s.res i).res j).res hk.hom = (t.res j).res hk.hom :=
      hb.injective (by ext p z; exact e p ⟨hk z.down⟩)
    exact congrArg (fun r : a.Sec Z ↦ r x ⟨hxZ⟩) this
  · intro v
    obtain ⟨U, hxU, s, rfl⟩ := b.exists_sec v
    obtain ⟨V, hi, hxV, hb⟩ := h U hxU.down
    obtain ⟨t, e⟩ := hb.surjective (s.res hi.hom)
    exact ⟨t x ⟨hxV⟩, congrArg (fun r : b.Sec V ↦ r x ⟨hxV⟩) e⟩

lemma Geom.isPush_of_basis {g : Geom (TopSite X) (TopSite Y)}
    {A : X → Type*} {B : Y → Type*}
    {a : Sheets (S := TopSite X) A} {b : Sheets (S := TopSite Y) B}
    {v : (g.pullSheets b).Hom a}
    (h : ∀ y (U : Opens Y), y ∈ U →
      ∃ V ≤ U, y ∈ V ∧ Bijective (g.topSec v V)) :
    g.IsPush v := by
  intro y
  refine Sheets.Hom.bijective_of_basis _ y fun U hy ↦ ?_
  obtain ⟨V, e, hy, hv⟩ := h y U hy
  refine ⟨V, e, hy, ?_⟩
  rw [← ((g.isPush_counit a).bijective_topSec V).of_comp_iff']
  have : g.topSec (g.counit a) V ∘ (g.transpose v).comp = g.topSec v V := by
    funext s
    ext p x
    exact g.counit_transpose v p (s _ x)
  exact this.symm ▸ hv

lemma ModSh.Map.isPush_of_basis
    (h : ∀ y (U : Opens Y), y ∈ U →
      ∃ V ≤ U, y ∈ V ∧ Bijective (u.app V)) :
    u.IsPush :=
  Geom.isPush_of_basis (v := u.toSheets) h

lemma RingSh.Map.isPush_of_basis
    (h : ∀ y (U : Opens Y), y ∈ U →
      ∃ V ≤ U, y ∈ V ∧ Bijective (φ.app V)) :
    φ.IsPush :=
  Geom.isPush_of_basis (v := φ.toSheets) h

end OAI.NumberTheory.Transcendence
