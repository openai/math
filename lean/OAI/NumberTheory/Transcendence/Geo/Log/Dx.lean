module

public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh

/-!
# Derivatives on sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X} {P : PrelogSh A}
variable (D : DiffSh P) {U : X.pt → Type*} {d : Sheets U}

def dx : A.Over d →+ D.omega.Over d :=
  AddMonoidHom.mk' (fun x => Sheets.Hom.comp ⟨_, D.map_dx⟩ x)
    (fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add ..))

def dlog (x : P.Over d) : D.omega.Over d :=
  Sheets.Hom.comp ⟨_, D.map_dlog⟩ x

@[simp] lemma dx_apply (x : A.Over d) (p y) :
    D.dx x p y = (D.stalk p).dx (x p y) := rfl

@[simp] lemma dlog_apply (x : P.Over d) (p y) :
    D.dlog x p y = (D.stalk p).dlog (x p y) := rfl

@[simp] lemma dx_one : D.dx (1 : A.Over d) = 0 := by ext; simp

lemma dx_mul (x y : A.Over d) : D.dx (x*y) = x • D.dx y + y • D.dx x := by
  ext; exact Diff.dx_mul ..

@[simp] lemma dlog_one : D.dlog (1 : P.Over d) = 0 := by ext; simp

lemma dlog_mul (x y : P.Over d) : D.dlog (x*y) = D.dlog x + D.dlog y := by
  ext; exact Diff.dlog_mul ..

lemma dx_α (x : P.Over d) : D.dx ((P.over d).α x) = (P.over d).α x • D.dlog x := by
  ext; exact Diff.dx_α ..

lemma over_iff {K : Type*} [CommRing K] {σ : K →+* A.Sections} :
    D.Over σ ↔ ∀ k, D.dx (σ k) = 0 :=
  ⟨fun h k => by ext p; exact h k p,
    fun h k p => congrArg (fun s => s p ()) (h k)⟩

variable {D}
variable {Y : Site} {B : RingSh Y} {Q : PrelogSh B} {E : DiffSh Q}
variable {V : Y.pt → Type*} {e : Sheets V} {f : Geom Y X} {a : RingSh.Map f A B}

section

variable {φ : P.Map Q a} (h : D.Allows E φ)

@[simp] lemma Allows.over_dx (m : e.Hom (f.pullSheets d)) (x : A.Over d) :
    h.omegaMap.over m (D.dx x) = E.dx (a.over m x) := by
  ext p; exact (h p).omegaMap_dx _

@[simp] lemma Allows.over_dlog (m : e.Hom (f.pullSheets d)) (x : P.Over d) :
    h.omegaMap.over m (D.dlog x) = E.dlog ((φ.over m).map x) := by
  ext p; exact (h p).omegaMap_dlog _

@[simp] lemma Allows.sections_dx (x : A.Sections) :
    h.omegaMap.sections (D.dx x) = E.dx (a.sections x) := by
  ext p; exact (h p).omegaMap_dx _

@[simp] lemma Allows.sections_dlog (x : P.Sections) :
    h.omegaMap.sections (D.dlog x) = E.dlog (φ.sections.map x) := by
  ext p; exact (h p).omegaMap_dlog _

end

variable (φ : P.Map Q a)

lemma rel_dx (m : e.Hom (f.pullSheets d)) (x : A.Over d) :
    (rel φ).dx (a.over m x) = 0 := by ext p; exact Diff.rel_dx (φ.stalk p) _

lemma rel_dlog (m : e.Hom (f.pullSheets d)) (x : P.Over d) :
    (rel φ).dlog ((φ.over m).map x) = 0 := by ext p; exact Diff.rel_dlog (φ.stalk p) _

lemma rel_dx_global (x : A.Sections) :
    (rel φ).dx (a.sections x) = 0 := by ext p; exact Diff.rel_dx (φ.stalk p) _

lemma rel_dlog_global (x : P.Sections) :
    (rel φ).dlog (φ.sections.map x) = 0 := by ext p; exact Diff.rel_dlog (φ.stalk p) _

end OAI.NumberTheory.Transcendence.DiffSh
