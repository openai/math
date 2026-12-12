module

public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.Log.Ordinary
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Generates
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-!
# Universal property of differential sheaf

For any of our differential calculi, the 1-forms represent sheaf derivations
satisfying the stated relations (including log, base-relative, chain rules as
appropriate). In the ordinary case (or more generally strict relative) the
log part can be left out.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X} {P : PrelogSh A} (D : DiffSh P)

variable (N : ModSh A)

@[ext] structure Derivation where
  dx : A.sheets.Hom N.sheets
  dlog : P.sheets.Hom N.sheets
  spec (p) : (D.stalk p).IsDeriv (RingHom.id _) (dx p) (dlog p)

@[ext] structure OrdinaryDerivation where
  dx : A.sheets.Hom N.sheets
  spec (p) : (D.stalk p).IsOrd (RingHom.id _) (dx p)

def derivation : D.Derivation D.omega where
  dx := ⟨_, D.map_dx⟩
  dlog := ⟨_, D.map_dlog⟩
  spec p := (D.stalk p).isDeriv

variable {D N}

def Derivation.postcomp {M : ModSh A} (δ : D.Derivation N) (f : N.Hom M) :
    D.Derivation M where
  dx := Sheets.Hom.comp ⟨_, f.good⟩ δ.dx
  dlog := Sheets.Hom.comp ⟨_, f.good⟩ δ.dlog
  spec p := (δ.spec p).map (f p)

def Derivation.ordinary (δ : D.Derivation N) : D.OrdinaryDerivation N :=
  ⟨δ.dx, fun p => (δ.spec p).isOrd⟩

lemma generates_dx_dlog (D : DiffSh P) :
    D.omega.Generates (A.sheets.prod P.sheets)
      (fun p a => (D.stalk p).dx a.1 + (D.stalk p).dlog a.2) where
  good := fun _ _ h => (D.map_dx h.1).add (D.map_dlog h.2)
  span p := by
    refine top_unique (fun w h => ?_)
    clear h
    induction w using Diff.omega_induction with
    | dx a => exact Submodule.subset_span ⟨(a,1), by simp⟩
    | dlog a => exact Submodule.subset_span ⟨(0,a), by simp⟩
    | add _ _ h k => exact add_mem h k
    | smul _ _ h => exact Submodule.smul_mem _ _ h

theorem derivation_universal (D : DiffSh P) (N : ModSh A) :
    Function.Bijective (fun f : D.omega.Hom N => D.derivation.postcomp f) := by
  constructor
  · intro f g e
    exact ModSh.Hom.ext (funext fun p => Diff.omega_ext
      (fun a => congrArg (fun δ => δ.dx p a) e)
      (fun a => congrArg (fun δ => δ.dlog p a) e))
  · intro δ
    refine ⟨⟨fun p => (δ.spec p).lift, ?_⟩, ?_⟩
    · rw [D.generates_dx_dlog.map_iff]
      intro U a h
      refine ((δ.dx.map h.1).add (δ.dlog.map h.2)).congr (fun p x => ?_)
      exact (congrArg₂ (· + ·) ((δ.spec p).lift_dx _).symm ((δ.spec p).lift_dlog _).symm).trans
        (map_add _ _ _).symm
    · ext p a
      · exact (δ.spec p).lift_dx a
      · exact (δ.spec p).lift_dlog a

variable {Y : Site} {B : RingSh Y} {Q : PrelogSh B}
  {f : Geom X Y} {a : RingSh.Map f B A} {φ : Q.Map P a}

lemma generates_dx (h : φ.IsStrict) :
    (rel φ).omega.Generates A.sheets (fun p => ((rel φ).stalk p).dx) where
  good := (rel φ).map_dx
  span p := by
    refine top_unique (fun w hw => ?_)
    clear hw
    obtain ⟨w,rfl⟩ := (Diff.rel_ordinary_bijective (h p)).surjective w
    induction w using Diff.triv_induction with
    | dx a =>
      exact Submodule.subset_span ⟨a, (((rel φ).stalk p).ordinary_allows.omegaMap_dx a).symm⟩
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem ordinary_universal (h : φ.IsStrict) (N : ModSh A) :
    Function.Bijective (fun f : (rel φ).omega.Hom N =>
      ((rel φ).derivation.postcomp f).ordinary) := by
  constructor
  · intro f g e
    refine ModSh.Hom.ext (funext fun p => LinearMap.ext_on ((generates_dx h).span p) ?_)
    rintro _ ⟨x,rfl⟩
    exact congrArg (fun δ => δ.dx p x) e
  · intro δ
    choose τ d using fun p => Diff.IsOrd.rel_lift (δ.spec p) (h p)
    refine ⟨⟨fun p => (d p).lift, ?_⟩, ?_⟩
    · exact ((generates_dx h).map_iff N _).mpr fun _ _ k =>
        (δ.dx.map k).congr fun p _ => ((d p).lift_dx _).symm
    · ext p a; exact (d p).lift_dx a

end OAI.NumberTheory.Transcendence.DiffSh
