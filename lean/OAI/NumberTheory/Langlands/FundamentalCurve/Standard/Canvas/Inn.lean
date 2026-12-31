module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.TokenCard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Leaves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Flux
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.TimeLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SliceModel

/-!
# Coefficients in the span
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Shape Sites CategoryTheory
variable {k : Type} [Field k] {C : Canvas k}
    {A : OpenSubgroup C.K}
    {ι : Type} [Fintype ι] [DecidableEq ι]



/-!
Bridge to all coefficient conclusions.
In particular all the generic classification and functoriality
theorems (`Sites.BundleClassification` etc.) combine directly
with the span label, also after taking flow quotients.
-/

theorem Card.flow_universal {L : C.Card} (u : L.label.Universal) :
    (L.label.flowLabel Shape.flow L.stable).Universal := u.flowLabel _ _

theorem time_roots : HasRoots Time := by
  intro t n hn
  refine ⟨Multiplicative.ofAdd (t.toAdd / n), ?_⟩
  change n • (t.toAdd / (n : ℝ)) = t.toAdd
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

theorem compact_band (S : Cof) : CompactSpace (C.Band (right S)) :=
  inferInstanceAs (CompactSpace (C.GroupAt S))

namespace Card.Tags
variable {L : C.Card} {i : Timed}

theorem shift (t : L.Tags) (h : ok i.obj left) (w : Time)
    (X : (C.span.obj i).Test) (x) :
    ((L.label.flowLabel Shape.flow L.stable).T i).trans
      ((C.span.deck (Shape.flow.time i)).shift w X) x = (1, Disc.of w⁻¹) := by
  rw [Pseudo.Label.flowLabel_shift, t.gauge h, inv_one]

theorem retraction (h : ok i.obj left) (k : C.K) :
    toK C.K i.obj (fromK C.K i.obj k) = k := by
  rcases i with ⟨_|_|_⟩ <;> first | rfl | cases h

/-- On plain nodes (left or middle), a field cover is also presented by
the deck subgroup quotient. Use `TagLeaf.dense`. -/
theorem leaf (t : L.Tags) (h : ok i.obj left) (a : C.Has A i.obj) :
    (C.deck i).deck.TagLeaf ((L.label.T i).push a.sheets)
      ((leafAction A).toMonoidHom.comp (toK C.K i.obj)) (↑(1 : C.K))
      ((fromK C.K i.obj).comp A.toSubgroup.subtype) where
  injective := by
    rcases i with ⟨_|_|_⟩ <;> first | exact fun _ _ e => Subtype.ext e | cases h
  stab g := by
    refine (fixes_leaf A (toK C.K i.obj g)).trans ?_
    constructor
    · intro r
      refine ⟨⟨_,r⟩,?_⟩
      rcases i with ⟨_|_|_⟩ <;> rfl
    · rintro ⟨g,rfl⟩
      change toK C.K i.obj (fromK C.K i.obj g.val) ∈ A
      rw [retraction h]
      exact g.property
  transitive s := by
    obtain ⟨k,hk⟩ := MulAction.exists_smul_eq C.K (↑(1 : C.K) : Leaves A) s
    refine ⟨fromK C.K i.obj k, ?_⟩
    change toK C.K i.obj (fromK C.K i.obj k) • (↑(1 : C.K) : Leaves A) = _
    rw [retraction h]
    exact hk
  trans f x := by
    change a.sheets ((L.label.T i).trans f x) =
      leafAction A (toK C.K i.obj ((C.deck i).deck.tag f)⁻¹)
    rw [t.trans h, map_inv, map_inv, map_inv, a.sheets_pi]


/-- Bundle transport on the base-leaf lift agrees with the pulled-back fiber
representation on field deck tags (including trivial upstairs restriction). -/
theorem leaf_frame (t : L.Tags) (h : ok i.obj left)
    {a : C.Has A i.obj} (V : SheetRep a.sheets ι)
    {X Y : (C.span.obj i).Test} (f : X ⟶ Y) (x) (k : A)
    (w : (C.deck i).deck.tag f = fromK C.K i.obj k.val) :
    (V.bundle (L.label.T i)).mat f x (↑(1 : C.K)) =
      V.fiber a.isStab (C.on A i.obj k)⁻¹ := by
  rw [V.bundle_mat, t.trans h, w, retraction h]
  rfl

end Card.Tags


namespace Has
variable {i : Shape} {a : C.Has A i}

private theorem leafTr : SheetTransitive (leafAction A) :=
  ⟨inferInstance, MulAction.exists_smul_eq C.K⟩

private theorem leafStab :
    IsSheetStab (leafAction A) (↑(1 : C.K)) (subgroupIncl A.toSubgroup) where
  isEmbedding := Topology.IsEmbedding.subtypeVal
  fixes x := (fixes_leaf A _).mpr x.property
  mem h := ⟨⟨_,(fixes_leaf A _).mp h⟩,rfl⟩

/-- The continuity condition on coefficients: equivalent on sheet matrices
or fiber. -/
theorem continuous_mat_iff (V : SheetRep a.sheets ι) :
    Continuous (fun k => V.mat (C.pi i k)) ↔
      Continuous (fun k => V.fiber a.isStab (C.on A i k)) :=
  V.continuous_mat_iff _ (fun k => (a.sheets_pi k).symm) leafTr
    a.isStab leafStab _ (fun _ => rfl)

/-- Also equivalent on pushforward coefficient. -/
theorem continuous_flat_iff [Fintype (Leaves A)] [DecidableEq (Leaves A)]
    (V : SheetRep a.sheets ι) :
    Continuous (fun k => V.flat (C.pi i k)) ↔
      Continuous (fun k => V.fiber a.isStab (C.on A i k)) :=
  V.continuous_flat_iff _ (fun k => (a.sheets_pi k).symm) leafTr
    a.isStab leafStab _ (fun _ => rfl)


theorem continuous_timed_iff (V : SheetRep (a.sheets.withTime (Disc Time)) ι) :
    Continuous (fun z : C.K × Time => V.mat (C.pi i z.1, Disc.of z.2)) ↔
      Continuous (fun z : A × Time =>
        V.fiber (a.isStab.withTime _) (C.on A i z.1, Disc.of z.2)) :=
  V.continuous_mat_iff ((C.pi i).prodMap Disc.of.toMonoidHom)
    (tr := leafTr.withTime Time) (fun z => (a.sheets_pi z.1).symm)
    (a.isStab.withTime _) (leafStab.withTime _)
    ((C.on A i).prodMap Disc.of.toMonoidHom) (fun _ => rfl)

end Has

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

