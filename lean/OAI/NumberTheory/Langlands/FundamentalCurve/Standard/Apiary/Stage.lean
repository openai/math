module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary.Cut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Route
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Change
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Membership

/-!
# Standard comparison on field-cover slices
-/

@[expose] public section

noncomputable section

/-! ## Density after passing to slices -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

open CategoryTheory Sites

variable {k : Type} [Field k] {D E : Display k} {F : DisplayMap D E}
variable {S T : Type} {P : Sheet D S} {Q : Sheet E T}
variable (v : SheetMap P (Q.pull F))

theorem dominates [IsSite E] (bij : ∀ X x, Function.Bijective (v.val X x))
    (d : DominatesByChart F) : Dominates (raise v) := by
  have t (i : T) : ∃ X, ∃ u : (raise v).obj X ⟶ cell Q d.y i,
      Function.Injective (coeff (baseMap u)) := by
    classical
    let r (f : S → T) (t : T) (h : Function.Bijective f) := h.2 t
    let l (x : d.x.base.space) := (r _ (Q.trans d.test x i) (bij d.x x)).choose
    have lc : IsLocallyConstant l := by
      rw [(IsLocallyConstant.iff_exists_open _)]
      intro x
      let g y := (v.val d.x y,Q.trans d.test y i)
      have : IsLocallyConstant g :=
        (v.locally _).prodMk ((locallyDiscrete (Q.trans d.test).continuous).comp (· i))
      obtain ⟨U,hU,xU,h⟩ := (IsLocallyConstant.iff_exists_open _).mp this x
      refine ⟨U,hU,xU,fun y hy => ?_⟩
      have b := Prod.mk.inj (h y hy)
      simp only [l,b.1,b.2]
    exact ⟨_, arr (X := (raise v).obj (P.slices.test _ ⟨l,lc⟩)) d.test
      (fun x => (r _ _ (bij d.x x)).choose_spec), d.injective⟩
  constructor
  · intro U e
    have van (i) : U.on (cell Q d.y i) = ⊥ := by
      obtain ⟨X,f,b⟩ := t i
      have dense := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
        (coeff (baseMap f)).toRingHom).mpr
        (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp b).le bot_le)
      refine bot_unique fun y hy => ?_
      obtain ⟨x,hx⟩ := dense.exists_mem_open (U.on (cell Q d.y i)).isOpen ⟨y,hy⟩
      have : x ∈ U.on ((raise v).obj X) := by rw [← U.map f]; exact hx
      rw [show U.on _ = ⊥ from congrArg (fun W => W.on X) e] at this
      exact this
    refine Display.Patch.ext fun Y => bot_unique fun y hy => ?_
    obtain ⟨Z,f,z, -, ⟨i,g,-⟩,rfl⟩ :=
      (cell_locally (X := Y) (d.reaches _).some).point y
    have : z ∈ U.on Z := by rw [← U.map f]; exact hy
    rw [← U.map g,van,preimage_bot] at this
    exact this
  · intro I e
    have van (i) : I.on (cell Q d.y i) = ⊥ := by
      obtain ⟨X,f,b⟩ := t i
      rw [← Ideal.map_eq_bot_iff_of_injective b,I.map]
      exact congrArg (fun J => J.on X) e
    refine Display.Eqn.ext fun Y => bot_unique (Locally.ideal_le ?_)
    refine (cell_locally (d.reaches _).some).mono ?_
    rintro Z f ⟨i,g,-⟩
    rw [I.map, ← I.map g,van,Ideal.map_bot]
    exact bot_le
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

/-! ## The field-cover arrows -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

open CategoryTheory Sites

open Forms Canvas Shape Songbook
variable {k : Type} [Field k] {C : Canvas k}
variable {A A' : OpenSubgroup C.K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i j : Timed}

variable (U : C.Scorebook) (L : C.Card)
variable (f : i ⟶ j) (e : A ≤ A') (a : C.Here A i) (q : C.Here A' j)

abbrev shelf := (L.label.T i).push a.sheets
variable {a} in
abbrev book (V : Verse a ι) : SheetBundle (shelf L a) ι :=
  V.bundle (L.label.T i)

abbrev shorter :=
  (a.restrict f.base.ok q e).sheet (L.label.T i)

/-- Arrow to the stage-cover, in model sheet frames. -/
abbrev goes : SheetMap (shelf L a) ((shelf L q).pull (C.span.map f)) :=
  (SheetMap.change (L.label.sheet f q.sheets)).comp (shorter L f e a q)

variable {q}
abbrev composes (V : Verse q ι) :
    (((book L V).pull (C.span.map f)).reindex (goes L f e a q)).Hom
      (book L (versePull f e a V)) :=
  (L.label.bundle f V).symm.hom.reindex (shorter L f e a q)

abbrev sends (V : Verse q ι) :=
  onHom _ _ _ (composes L f e a V)

/-- Both density assertions after passing to a field cover. -/
theorem field_density (q : C.Here A j) :
    Dominates (raise (goes L f le_rfl a q)) := by
  refine dominates _ (fun X x => ?_) (C.chartDominates f)
  have h : restrictLeaf (H := A) le_rfl = id :=
    funext fun s => Quotient.inductionOn s (fun _ => rfl)
  change Function.Bijective (((L.label.sheet f q.sheets).val X x) ∘ restrictLeaf le_rfl)
  rw [h,Function.comp_id]
  exact EquivLike.bijective _

variable [Points k]
variable [Fintype (Leaves A)] [DecidableEq (Leaves A)]

variable {a} in
abbrev copiesOf (V : Verse a ι) :
    FieldSections U L V →ₗ[ℂ] Γₘ (comb (node U i) (book L V)) :=
  solos (node U i) (book L V)

theorem copies_play [Fintype (Leaves A')] [DecidableEq (Leaves A')] (V : Verse q ι) x :
    copiesOf U L (versePull f e a V) (fieldPlay f e a V U L x) =
      (sends L f e a V).lines (fun X => mapping U f ((down _).obj X)) (copiesOf U L V x) :=
  slice_hom (node U i) _ (node U j) _ _ (composes L f e a V)
    (mapping U f) (router f e V L)
    (fun X p => router_eq f e V L X p) (fun X => look_fieldPlay f e V L X a U x)

variable {a}
variable {ν : Type} [Fintype ν] [DecidableEq ν]
variable {V : Verse a ι} {W : Verse a ν}
variable {m} (h : V.Intertwines W m)

omit [Points k] [Fintype (Leaves A)] [DecidableEq (Leaves A)] in
abbrev directs :=
  onHom (book L W) (book L V) (F := .id _) (SheetMap.id (shelf L a))
    (h.hom _)

theorem copies_via x :
    copiesOf U L W (via h.flat x) = (directs L h).lines
      (fun _ => Deco.hom_id _) (copiesOf U L V x) :=
  slice_hom (node U i) (book L W) (node U i) (book L V) (F := .id _) (SheetMap.id _)
    (h.hom _) (fun _ => Deco.hom_id _)
    (x := via h.flat x) (y := x)
    (fun _ => .const _ (route id m)) (fun _ _ => rfl) (fun _ => rfl)
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

/-! ## Time on slices -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

open CategoryTheory Sites

open Forms Canvas Shape Songbook
variable {k : Type} [Field k] {C : Canvas k}
variable {A : OpenSubgroup C.K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i : Timed}

variable (U : C.Scorebook) (L : C.Card)
variable (a : C.Here A i) (t : Time)

local notation "f" => Shape.flow.time i t

/-- The comparison sheet map. -/
abbrev travel :
    SheetMap (shelf L a) ((shelf L a).pull (C.span.map f)) :=
  goes L f le_rfl a a

abbrev lifted := raise (travel L a t)

abbrev note :=
  (L.onTime.T i).push (a.sheets.withTime (Disc Time))

abbrev travel_arrow (C : Canvas k) (i : Timed) (t : Time) :=
  (C.span.deck (Shape.flow.time i)).shift t

/-- On this test, transport along the time arrow is inverse to comparison. -/
theorem travel_trans X x :
    ⇑((note L a).trans (travel_arrow C i t X) x)⁻¹ = (travel L a t).val X x := by
  change ⇑(a.sheets (((L.label.flowLabel Shape.flow L.stable).T i).trans
    ((C.span.deck (Shape.flow.time i)).shift t X) x).1)⁻¹ = _
  rw [L.label.flowLabel_shift]
  change ⇑(a.sheets ((L.label.gauge f).val X x)⁻¹)⁻¹ =
    (a.sheets ((L.label.gauge f).val X x) ∘ restrictLeaf le_rfl)
  have h : restrictLeaf (H := A) le_rfl = id :=
    funext fun s => Quotient.inductionOn s (fun _ => rfl)
  rw [map_inv, inv_inv, h, Function.comp_id]

variable {a} (V : TimedVerse a ι) (X : (site (shelf L a)).Test)

abbrev bookTime : SheetBundle (note L a) ι :=
  V.bundle (L.onTime.T i)

/-- Matrix of transport on the time arrow, at the target leaf.
(The time arrow is over identity.) -/
def travelMatrix : LeafMat X.base.unop ι ι :=
  dropGL ⟨_,continuous_read
    ((bookTime L V).mat (travel_arrow C i t ((down _).obj X))).continuous
    (leaf_locally ((lifted L a t).obj X))⟩

variable [Fintype (Leaves A)] [DecidableEq (Leaves A)] [Points k]

theorem copies_time x :
    look X (copiesOf U L V.noTime (runField U L V t x)) =
      warp (mapping U f ((down _).obj X)) (travelMatrix L t V X)
        (look ((lifted L a t).obj X) (copiesOf U L V.noTime x)) := by
  let u := travel_arrow C i t ((down _).obj X)
  let s := book L V.noTime
  let b := bookTime L V
  let r := travel L a t
  refine slice_rule (node U i) s (node U i) s r (mapping U f) X
    (fun p => fun i => (b.mat u p (r.val ((down _).obj X) p i)).val)
    (travelMatrix L t V X) (fun _ => rfl) (dropGL (b.flat.trans u))
    (fun p => ?_) (look_timed V.flat t x ((down _).obj X))
  exact congrArg (fun z => route z fun i => (b.mat u p (z i)).val)
    (travel_trans L a t ((down _).obj X) p)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary
