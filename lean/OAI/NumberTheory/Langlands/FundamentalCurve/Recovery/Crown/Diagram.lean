module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.PseudoDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Pseudo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown.Panels
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place.PlaceOps

/-!
# Inertia: row packing and coherent sections
-/

/-!
## Independent columns of rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown

open CategoryTheory



open Shadow Record Cardinal

variable {κ : Cardinal.{0}} (R : Rows κ) (V D : Type) [Group D]

/-- On a panel, take one full column at each vertex; relabel by action. -/
structure Pack (pull : D → R.Token → R.Token) where
  action (d e t) : pull d (pull e t) = pull (e * d) t
  bank : Place (fun i : V × R.Row => R.label i.2) R.label
  slot (p : Panel V D) : R.Row ≃ (p.support × R.Row)
  label (p i) : pull (p.tag (slot p i).1) (R.label (slot p i).2) = R.label i

variable {V D}

theorem Pack.nonempty (pull : D → R.Token → R.Token) (unit : ∀ t, pull 1 t = t)
    (action : ∀ d e t, pull d (pull e t) = pull (e * d) t) (small : #V ≤ κ) :
    Nonempty (Pack R V D pull) := by
  obtain ⟨bank⟩ := Place.nonempty_of_large (fun i : V × R.Row => R.label i.2) R.label
    (fun t => by
      show _ ≤ #{i // R.label i = t}
      rw [mk_prod, lift_id, lift_id, R.fiber_eq]
      exact mul_le_of_le R.aleph0_le small R.row_le)
  let g (p : Panel V D) (j : p.support × R.Row) := pull (p.tag j.1) (R.label j.2)
  have card (p) (t) : #{j // g p j = t} = κ := by
    apply le_antisymm
    · apply (mk_subtype_le _).trans
      rw [mk_prod, lift_id, lift_id]
      exact mul_le_of_le R.aleph0_le ((mk_subtype_le _).trans small) R.row_le

    · obtain ⟨x,hx⟩ := p.nonempty
      let s := pull (p.tag x)⁻¹ t
      let f (i : {i // R.label i = s}) : {j // g p j = t} :=
        ⟨(⟨x,hx⟩,i.1), by
          change pull (p.tag x) (R.label i.1) = t
          rw [i.2, show s = _ from rfl, action, inv_mul_cancel, unit]⟩
      refine (R.fiber_eq s).ge.trans (mk_le_of_injective (f := f) ?_)
      exact fun _ _ h => Subtype.ext (congrArg (fun j => j.val.2) h)
  let φ (p) (t) := (Cardinal.eq.mp ((R.fiber_eq t).trans (card p t).symm)).some
  exact ⟨action, bank, fun p => Equiv.ofFiberEquiv (φ p),
    fun p i => Equiv.ofFiberEquiv_map (φ p) i⟩


namespace Pack

variable {R} {pull : D → R.Token → R.Token} (P : Pack R V D pull)
variable {p q r : Panel V D} {d e f : D}

/-- Physical position in the pool, colors not preserved. -/
def pos (p) (i) := P.bank ((P.slot p i).1,(P.slot p i).2)

theorem pos_injective (p) : Function.Injective (P.pos p) := by
  intro i j h
  have w := P.bank.injective h
  exact (P.slot p).injective
    (Prod.ext (Subtype.ext (congrArg Prod.fst w)) (Prod.mk.inj w).2)

theorem pos_wire {W} (wire : R.Token → W) (hw : ∀ d i, wire (pull d i) = wire i) (p i) :
    wire (R.label (P.pos p i)) = wire (R.label i) := by
  rw [pos, P.bank.label]
  exact (hw _ _).symm.trans (congrArg wire (P.label p i))

theorem has_plan (h : Edge p q d) (i) :
    ∃ j, P.pos p j = P.pos q i ∧ R.label j = pull d (R.label i) := by
  rcases hs : P.slot q i with ⟨⟨x,hx⟩,a⟩
  obtain ⟨j,hj⟩ := (P.slot p).surjective (⟨x,h.subset hx⟩,a)
  refine ⟨j,by simp [pos,hj,hs],?_⟩
  calc
    _ = pull (p.tag x) (R.label a) := by rw [← P.label p j, hj]
    _ = pull d (pull (q.tag x) (R.label a)) := by rw [P.action,h.label x hx]
    _ = pull d (R.label i) := by rw [← P.label q i,hs]


/-- Arrow of charts to any compatible subpanel. -/
def plan (h : Edge p q d) : Placement R R (pull d) :=
  ⟨⟨fun i => (P.has_plan h i).choose, by
      intro i j z
      apply P.pos_injective q
      dsimp only at z
      rw [← (P.has_plan h i).choose_spec.1, ← (P.has_plan h j).choose_spec.1, z]⟩,
    fun i => (P.has_plan h i).choose_spec.2⟩

theorem pos_plan (h : Edge p q d) (i) : P.pos p (P.plan h i) = P.pos q i :=
  (P.has_plan h i).choose_spec.1

theorem plan_comp (h : Edge p q d) (k : Edge q r e) (l : Edge p r f) (i) :
    P.plan h (P.plan k i) = P.plan l i :=
  P.pos_injective p (by rw [pos_plan, pos_plan, pos_plan])

end Pack

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown

end
end

/-!
## Point diagrams in a record presentation and coherent inertia
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown

open CategoryTheory



open Record Sites

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} (T : Transport k κ)

section

open Record.Chart

variable {X Y Z : Record.Chart κ (Aff k)} {s : X.Map Y} {t : Y.Map Z} {u : X.Map Z}

private abbrev cmp {a} (A : Choice s a) : (T.push s).obj a ⟶ A.out :=
  (T.one s).cmp ((T.one s).place _) A

private theorem cmp_comp {a} (h : Comp s t u) (A : Choice s a) (B : Choice t A.out) :
    T.compositor h a ≫ (T.push t).map (cmp T A) ≫ cmp T B =
      cmp T (Choice.composite h A B) := by
  unfold cmp
  erw [← Category.assoc, T.comp_first]
  let C := (T.one t).place A.out
  have e : (T.one u).cmp (Choice.composite h A C) (Choice.composite h A B) =
      (T.one t).cmp C B := by
    rw [TransportOne.cmp, T.compose, TransportOne.send_id]
    rfl
  rw [← e]
  exact (T.one u).cmp_trans ..

variable {a : X.model.Test}

/-- Version allowing a different record yielding the same output (no casts). -/
private theorem cmp_eq {p q : s.Plan} (e : p = q) {z} {hp hq} :
    cmp T (a := a) ⟨p,z,hp⟩ = cmp T (a := a) ⟨q,z,hq⟩ := by
  cases e; rfl

end

variable {C : Type} [SmallCategory C] {c : C}
variable (S : System κ (Aff k) C)
variable {D V : Type} [Group D] {n : Net V D} {U : Aff k}

structure Points (n : Net V D) (φ : D →* End c) (U : Aff k) where
  atPt (p : Face n) : U ⟶ (S.chart c).obj
  plan {p q : Face n} {d} : Incident p q d → (S.map (φ d)).Plan
  eqn {p q d} (h : Incident p q d) : atPt p ≫ (S.map (φ d)).run (plan h) = atPt q
  comp {p q r d e f} (h : Incident p q d) (i : Incident q r e) (j : Incident p r f) (a) :
    plan h (plan i a) = plan j a

namespace Points

variable {S} {φ : D →* End c} (P : Points S n φ U)

abbrev quotPt (p : Face n) : ((S.pseudo T).deck φ).quot.Test :=
  ((S.pseudo T).deck φ).incl.obj (Record.Chart.test (P.atPt p))

variable {p q r : Face n} {d e f : D}

private abbrev choice (h : Incident p q d) :
    Record.Chart.Choice (S.map (φ d)) (Record.Chart.test (P.atPt p)) :=
  ⟨_,_,P.eqn h⟩

private def arrow (h : Incident p q d) : P.quotPt T p ⟶ P.quotPt T q :=
  ⟨d, Pseudo.arr (φ d) (cmp T (P.choice h)), rfl⟩

private theorem base_arrow (h : Incident p q d) :
    baseMap (P.arrow T h) = 𝟙 U :=
  (T.one _).base_cmp _ (P.choice h)


private theorem arrow_comp (h : Incident p q d) (i : Incident q r e) (j : Incident p r f)
    (a : e * d = f) : P.arrow T h ≫ P.arrow T i = P.arrow T j := by
  have s : φ d ≫ φ e = φ f := (map_mul φ e d).symm.trans (congrArg φ a)
  refine Pseudo.DeckArr.ext a ?_
  change Pseudo.arr _ _ ≫ Pseudo.arr _ _ = Pseudo.arr _ _
  erw [Pseudo.arr_comp_arr _ _ _ _ s]
  apply congrArg
  refine (cmp_comp T (S.comp_of_eq s) (P.choice h) (P.choice i)).trans ?_
  exact cmp_eq T (Shadow.Place.ext (P.comp h i j))

private instance (h : Incident p q d) : IsIso (P.arrow T h) := by
  apply (IsPrest.cartesian _).isIso
  rw [P.base_arrow]
  exact inferInstanceAs (IsIso (𝟙 U))

private def diagram : Diagram (P.quotPt T) where
  arrow h := asIso (P.arrow T h)
  comp := P.arrow_comp T


private theorem tracks :
    Tracks (P.diagram T) (fun g d => ((S.pseudo T).deck φ).tag g = d ∧ baseMap g = 𝟙 U) where
  arrow h := ⟨rfl, P.base_arrow T h⟩
  inv h := by
    constructor
    · rw [Deck.tag_inv,h.1]
    · rw [baseMap_inv]
      simp [h.2]
  comp h i := by
    constructor
    · rw [Deck.tag_comp,h.1,i.1]
    · rw [baseMap_comp,h.2,i.2]; exact Category.id_comp _

open Join in
/-- Section of the projection on inertia. -/
theorem section_exists (P : Points S (net D) φ U) :
    ∃ θ : D →* End (P.quotPt T (single _ aV)),
      ∀ d, ((S.pseudo T).deck φ).tag (θ d) = d ∧ baseMap (θ d) = 𝟙 U :=
  ⟨_,(P.tracks T).loop⟩

end Points

/-- Retagging a section by a different group. -/
theorem retag {H L : Type} [Group H] [Group L] {P : Pseudo k C} (b : (P.obj c).Test)
    {φ : D →* End c} (θ : D →* End ((P.deck φ).incl.obj b))
    (h : ∀ d, (P.deck φ).tag (θ d) = d ∧ baseMap (θ d) = 𝟙 b.base)
    (ψ : H →* End c) (u : L →* H) (v : L →* D)
    (s : ∀ l, φ (v l) = ψ (u l)) :
    ∃ η : L →* End ((P.deck ψ).incl.obj b),
      ∀ l, (P.deck ψ).tag (η l) = u l ∧ baseMap (η l) = 𝟙 b.base := by
  have idx (l) : (θ (v l)).total.idx = ψ (u l) :=
    (θ (v l)).idx.trans ((congrArg φ (h (v l)).1).trans (s l))
  refine ⟨{ toFun := fun l => ⟨_,_,idx l⟩, map_one' := ?_, map_mul' := ?_ },
    fun l => ⟨rfl,(h (v l)).2⟩⟩
  · have e := congrArg Pseudo.DeckArr.total (map_one (θ.comp v))
    exact Pseudo.DeckArr.ext (map_one u) e
  · intro a b
    have e := congrArg Pseudo.DeckArr.total (map_mul (θ.comp v) a b)
    exact Pseudo.DeckArr.ext (map_mul u a b) e

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown

end
end
