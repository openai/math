module

public import OAI.NumberTheory.Transcendence.Geo.Log.Compact
public import OAI.NumberTheory.Transcendence.Geo.Log.Open
public import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Faithful
import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh

/-! # Uniqueness of forms by restriction to a dense open -/

public section

open AlgebraicGeometry CategoryTheory Function Filter Topology

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
variable {x : X}

lemma app_injective_𝒪 (U : X.Opens) : Function.Injective (f.map𝒪.app U) := by
  intro a b e
  obtain ⟨s, rfl⟩ := (X.secEquiv U).surjective a
  obtain ⟨t, rfl⟩ := (X.secEquiv U).surjective b
  rw [← f.secEquiv_app, ← f.secEquiv_app] at e
  rw [f.app_injective U ((Y.secEquiv _).injective e)]

lemma eq_of_dense_𝒪 {a b : X.𝒪.Raw} (ha : X.𝒪.RegAt x a) (hb : X.𝒪.RegAt x b)
    (e : ∀ᶠ z in 𝓝 x, z ∈ Set.range f → a z = b z) : a x = b x := by
  obtain ⟨U, sub, op, hx⟩ := mem_nhds_iff.mp ((ha.eventually.and hb.eventually).and e)
  have ea : X.𝒪.RegOn U a := fun _ hz => (sub hz).1.1
  have eb : X.𝒪.RegOn U b := fun _ hz => (sub hz).1.2
  have : ea.sec (U := ⟨U, op⟩) = eb.sec := app_injective_𝒪 f _ <|
    Sheets.Hom.ext (funext fun y => funext fun hy =>
      congrArg (f.mapOs y) ((sub hy.down).2 ⟨y, rfl⟩))
  exact congrArg (fun s => s.app x ⟨hx⟩) this

variable {M : ModSh X.𝒪} {s t : M.Raw}

lemma FreeAt.eq_of_dense {ι : Type*} (h : M.FreeAt x ι)
    (hs : M.RegAt x s) (ht : M.RegAt x t)
    (e : ∀ᶠ z in 𝓝 x, z ∈ Set.range f → s z = t z) : s x = t x := by
  obtain ⟨_, hl, hb⟩ := freeAt_iff.mp h
  obtain ⟨g, hg, inv⟩ := hl.exists_inverse hb
  apply inv.self_of_nhds.2.injective
  exact Finsupp.ext fun i => eq_of_dense_𝒪 f
    ((RingSh.free_regAt_iff.mp (hg.regAt hs)).1 i)
    ((RingSh.free_regAt_iff.mp (hg.regAt ht)).1 i)
    (e.mono fun z he hz => congrArg (fun a => g z a i) (he hz))

lemma VBAt.eq_of_dense (h : M.VBAt x) (hs : M.RegAt x s) (ht : M.RegAt x t)
    (e : ∀ᶠ z in 𝓝 x, z ∈ Set.range f → s z = t z) : s x = t x :=
  let ⟨_, _, fr⟩ := h
  fr.eq_of_dense f hs ht e

end OAI.NumberTheory.Transcendence.ModSh

namespace OAI.NumberTheory.Transcendence.LogFam.Map

variable {S : LogSch} {A B : LogFam S} (f : A ⟶ B)
  [IsOpenImmersion f.hom.hom] [QuasiCompact f.hom.hom] [IsSchemeTheoreticallyDominant f.hom.hom]

open DiffSpace

lemma sections_injective (h : f.hom.IsStrict) (vb : B.diff.omega.VB) (i : ℤ) :
    Function.Injective ((sections.map f.space).f i) := by
  have hr (s : (sections.obj B.space).E i) (x : B.X) :
      (B.diff.piece i).RegAt x (fun z => s.app z ()) :=
    (Sheets.regOn_univ (a := (B.diff.piece i).sheets)).mpr s.isGlobal trivial
  intro s t e
  refine Sheets.Hom.ext (funext fun x => funext fun _ =>
    (vb.piece i x).eq_of_dense f.hom.hom (hr s x) (hr t x) (.of_forall ?_))
  rintro _ ⟨y, rfl⟩
  exact (f.bijective_stalk_open h y i).injective
    (congrArg (fun s => s.app y ()) e)

end OAI.NumberTheory.Transcendence.LogFam.Map

namespace OAI.NumberTheory.Transcendence.Geo

open DiffSpace

lemma logsOpen_sections_injective [LogSch.DivisorFacts]
    {K : Type} [Field K] (X : SNC K) (i : ℤ) :
    Function.Injective (((logsOpen sections K).app (.op X)).f i) :=
  @LogFam.Map.sections_injective _ _ _ X.logJ X.openImm
    (inferInstanceAs (QuasiCompact X.j.hom))
    (inferInstanceAs (IsSchemeTheoreticallyDominant X.j.hom))
    X.logJ_strict X.boundary.vb i

end OAI.NumberTheory.Transcendence.Geo
