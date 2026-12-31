module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.MGL.Quot

/-!
# Local string poses

A `Quake` specifies one or two orders on a named leg set, rank-one
steps and analytic tags, for one slot. This includes ordinary chambers,
wall arrangements, and also deformations such as those for packet
motions. No clocks here; all data refer to the *folded* presentations.

`Pair` is total even for malformed arrangements: no need to
transport strings if a putative exchange isn't well formed. It describes
the pair space as a relation on sites. For adjacent exchange it imposes
precisely agreement of the labels and all vertices except possibly the
middle one, as well as auxiliary agreement.

Labels in this raw domain are actual points of the automorphic space, so
that one can run a physical assay. (As opposed to Stone labels, convenient
when discussing observation spaces.) Level equivalence and equivalence
under change of framing are not divided out.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL

abbrev StringTag (p : Nat.Primes) := Tag p (Tilt p (Cp p))

namespace FieldSetup

variable {F : Type} [Field F] [NumberField F]

/-- The finite data, typically kept fixed in a regime. -/
@[ext]
structure QuakeShape (S : FieldSetup F) where
  order : Bool → List S.Leg
  step : S.Leg → Step S.n S.Emb
  rank_one : ∀ i, (step i).rank = 1
  nodup : ∀ s, (order s).Nodup
  mem : ∀ s i, i ∈ order s

variable {S : FieldSetup F}

namespace QuakeShape

variable (a : S.QuakeShape)

abbrev arr (s : Bool) : Arrangement S.n S.Emb S.Leg where
  order := a.order s
  step := a.step
  aux := S.aux
  rank_one := a.rank_one
  nodup := a.nodup s
  mem := a.mem s

abbrev profile (s : Bool) := (a.arr s).profile

def Ordinary : Prop := a.order false = a.order true

def Adjacent (i j : S.Leg) : Prop :=
  ∃ l r,
    a.order false = l ++ i :: j :: r ∧
    a.order true = l ++ j :: i :: r

lemma arr_eq (h : a.Ordinary) : a.arr false = a.arr true := by
  unfold arr
  congr 1

end QuakeShape

namespace Scope

variable {p : Nat.Primes}

/-- `false` : left side; `true` : right side. -/
@[ext]
structure Quake (_l : S.Scope p) where
  shape : S.QuakeShape
  tag : S.clock.Panel → StringTag p

namespace Quake

variable {l : S.Scope p} (q : l.Quake)

abbrev arr := q.shape.arr
abbrev profile := q.shape.profile

def tags (s : Bool) :=
  Tags.ofTag (q.profile s) l.perm (fun i => q.tag ((q.arr s).panelEquiv i))

abbrev String (s : Bool) := (q.tags s).String

@[ext]
structure Site (s : Bool) where
  string : q.String s
  label : AutoSpace S.n F

def Compat (x : q.String false) (y : q.String true) : Prop :=
  (∀ i, x.aux i = y.aux i) ∧
    (∀ (i : (q.profile false).Vertex) (j : (q.profile true).Vertex),
      ((q.shape.order false).take i.val).Perm ((q.shape.order true).take j.val) →
        x.lat i = y.lat j)

/-- Paired sites: the domain for a scanner. -/
@[ext]
structure Pair where
  string : (s : Bool) → q.String s
  label : AutoSpace S.n F
  compat : q.Compat (string false) (string true)

variable {q}

def Pair.site (x : q.Pair) (s : Bool) : q.Site s :=
  ⟨x.string s, x.label⟩

end Quake
end Scope
end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
