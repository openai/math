module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Raw
public import OAI.NumberTheory.Transcendence.Geo.Log.DR

/-!
# Raw forms

Working directly with all families of stalk elements in differential
forms, e.g. writing a formula in terms of raw functions without
committing to open sets. Global homogeneous elements and their
identification with the complex of sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace DiffSpace

variable (X : DiffSpace)

/-- Raw forms are arbitrary stalk assignments. -/
abbrev raw := X.cdga.raw

def rawOf : X.pl.A.Raw →+* X.raw where
  toFun a p := (X.diff.stalk p).of (a p)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun p => map_add (X.diff.stalk p).of ..
  map_mul' _ _ := funext fun p => map_mul (X.diff.stalk p).of ..

lemma rawOf_apply (a : X.pl.A.Raw) (p) :
    X.rawOf a p = (X.diff.stalk p).of (a p) := rfl

lemma rawOf_mem (a : X.pl.A.Raw) : X.rawOf a ∈ X.raw.deg 0 :=
  fun p => (X.diff.stalk p).of_mem _

lemma rawOf_global {a : X.pl.A.Raw} (ha : X.pl.A.sheets.Global a) :
    X.cdga.sheets.Global (X.rawOf a) :=
  X.diff.map_of.global ha

def rawVal (i : ℤ) : (sections.obj X).E i →+ X.raw :=
  X.cdga.rawVal i

lemma rawVal_injective (i : ℤ) : Function.Injective (X.rawVal i) :=
  X.cdga.rawVal_injective i

variable {i j : ℤ}

lemma rawVal_global (x : (sections.obj X).E i) :
    X.cdga.sheets.Global (X.rawVal i x) :=
  X.cdga.rawVal_global x

lemma rawVal_deg (x : (sections.obj X).E i) :
    X.rawVal i x ∈ X.raw.deg i :=
  X.cdga.rawVal_deg x

lemma rawVal_d (h : i + 1 = j) (x : (sections.obj X).E i) :
    X.rawVal j ((sections.obj X).d h x) = X.raw.d (X.rawVal i x) :=
  X.cdga.rawVal_d h x

lemma rawVal_smul {R : Type} [CommRing R] (s : X.Scalar R) (r : R)
    (x : (sections.obj X).E i) :
    letI := sections.scalar s
    X.rawVal i (r • x) = X.rawOf (fun p => s.val r p ()) * X.rawVal i x := rfl

lemma exists_rawVal (ω : X.raw) (hd : ω ∈ X.raw.deg i) (hg : X.cdga.sheets.Global ω) :
    ∃ x, X.rawVal i x = ω :=
  X.cdga.exists_rawVal ω hd hg

variable {X} {Y Z : DiffSpace}

def Hom.raw (f : X ⟶ Y) : Y.raw.Hom X.raw := f.forms.raw

lemma Hom.raw_apply (f : X ⟶ Y) (ω : Y.raw) (p : X.site.pt) :
    f.raw.f ω p = (f.allows p).map.f (ω (f.arrow.base p)) := rfl

lemma Hom.raw_of (f : X ⟶ Y) (a : Y.pl.A.Raw) :
    f.raw.f (Y.rawOf a) = X.rawOf (f.arrow.toMap.ring.rawMap a) :=
  funext fun p => (f.allows p).map_of _

lemma Hom.raw_global (f : X ⟶ Y) {ω : Y.raw} (h : Y.cdga.sheets.Global ω) :
    X.cdga.sheets.Global (f.raw.f ω) :=
  f.forms.raw_global h

lemma rawVal_map (f : X ⟶ Y) (x : (sections.obj Y).E i) :
    X.rawVal i ((sections.map f).f i x) = f.raw.f (Y.rawVal i x) := rfl

lemma id_raw (ω : X.raw) : (𝟙 X : X ⟶ X).raw.f ω = ω := by
  rw [Hom.raw, forms_id]
  rfl

lemma comp_raw (f : X ⟶ Y) (g : Y ⟶ Z) (ω : Z.raw) :
    (f ≫ g).raw.f ω = f.raw.f (g.raw.f ω) := by
  rw [Hom.raw, forms_comp]
  rfl

end DiffSpace

namespace LogFam

open AlgebraicGeometry DiffSpace

variable {S T U : LogSch}
variable (X : LogFam S)

/-- Raw forms. -/
abbrev raw := X.diff.cdga.raw

def rawOf : X.total.X.Raw →+* X.raw := X.space.rawOf

/-- Section complex. -/
abbrev secCx := sections.obj X.space

def rawVal (i : ℤ) : X.secCx.E i →+ X.raw := X.space.rawVal i

/-- Local regularity. -/
abbrev RawRegAt (p : X.total.X) (ω : X.raw) : Prop :=
  X.diff.cdga.sheets.RegAt p ω

abbrev RawRegOn (s : Set X.total.X) (ω : X.raw) : Prop :=
  X.diff.cdga.sheets.RegOn s ω

lemma rawOf_apply (a : X.total.X.Raw) (p) :
    X.rawOf a p = (X.diff.stalk p).of (a p) := rfl

lemma rawOf_mem (a : X.total.X.Raw) : X.rawOf a ∈ X.raw.deg 0 :=
  X.space.rawOf_mem a

lemma regAt_rawOf {p} {a : X.total.X.Raw} (h : X.total.X.RegAt p a) :
    X.RawRegAt p (X.rawOf a) :=
  X.diff.map_of.regAt (X.total.X.regAt_𝒪.mpr h)

variable {X} {Y : LogFam T} {Z : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

lemma RawRegAt.d {p : X.total.X} {ω : X.raw} (h : X.RawRegAt p ω) :
    X.RawRegAt p (X.raw.d ω) :=
  X.diff.cdga.map_d.regAt h

lemma RawRegOn.d {s : Set X.total.X} {ω : X.raw} (h : X.RawRegOn s ω) :
    X.RawRegOn s (X.raw.d ω) :=
  fun _ hp => RawRegAt.d (h hp)

def Map.raw (f : X.Map Y u) : Y.raw.Hom X.raw := f.space.raw

lemma Map.raw_apply (f : X.Map Y u) (ω : Y.raw) (p) :
    f.raw.f ω p = (f.allows p).map.f (ω (f.hom.hom p)) := rfl

lemma Map.raw_of (f : X.Map Y u) (a : Y.total.X.Raw) :
    f.raw.f (Y.rawOf a) = X.rawOf (f.hom.hom.rawMap a) :=
  f.space.raw_of a

lemma Map.regAt_raw (f : X.Map Y u) {p} {ω : Y.raw}
    (h : Y.RawRegAt (f.hom.hom p) ω) :
    X.RawRegAt p (f.raw.f ω) :=
  f.allows.map.map.regAt (Sheets.RegAt.pull f.hom.hom.base.hom h)

lemma Map.raw_id (ω : X.raw) :
    (Map.raw (𝟙 X)).f ω = ω := by
  rw [Map.raw, Map.space_id]
  exact DiffSpace.id_raw (X := X.space) ω

lemma Map.raw_comp (f : X.Map Y u) (g : Y.Map Z v) (ω : Z.raw) :
    (g.comp f).raw.f ω = f.raw.f (g.raw.f ω) := by
  rw [Map.raw, Map.space_comp]
  exact DiffSpace.comp_raw ..

lemma Map.raw_congr (f : X.Map Y u) {u' : S ⟶ T} (f' : X.Map Y u')
    (h : f.hom = f'.hom) :
    f.raw = f'.raw :=
  congrArg DiffSpace.Hom.raw (Map.space_congr h)

variable (X)
variable {i j : ℤ}

lemma rawVal_injective (i : ℤ) : Function.Injective (X.rawVal i) :=
  X.space.rawVal_injective i

lemma rawVal_deg (x : X.secCx.E i) : X.rawVal i x ∈ X.raw.deg i :=
  X.space.rawVal_deg x

lemma rawVal_reg (x : X.secCx.E i) : X.RawRegOn Set.univ (X.rawVal i x) :=
  Sheets.regOn_univ.mpr (X.space.rawVal_global x)

lemma exists_rawVal (ω : X.raw) (hd : ω ∈ X.raw.deg i) (hg : X.RawRegOn Set.univ ω) :
    ∃ x, X.rawVal i x = ω :=
  X.space.exists_rawVal ω hd (show X.diff.cdga.sheets.Global ω from Sheets.regOn_univ.mp hg)

lemma rawVal_d (h : i + 1 = j) (x : X.secCx.E i) :
    X.rawVal j (X.secCx.d h x) = X.raw.d (X.rawVal i x) :=
  X.space.rawVal_d h x

variable {X} in
lemma rawVal_map (f : X.Map Y u) (x : Y.secCx.E i) :
    X.rawVal i ((sections.map f.space).f i x) = f.raw.f (Y.rawVal i x) := rfl

lemma rawVal_smul {R : Type} [CommRing R] (β : R →+* S.X.𝒪.Sections) (r : R)
    (x : X.secCx.E i) :
    letI := sections.scalar (X.spaceScalar β)
    X.rawVal i (r • x) =
      X.rawOf (X.π.hom.rawMap (fun p => β r p ())) * X.rawVal i x := rfl

end LogFam
end OAI.NumberTheory.Transcendence
