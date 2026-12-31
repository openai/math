module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.BigTorsor.Propagate
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous

/-!
# Reduction of structure group

The subsheaf generated (as a B-space) by a set of local frames satisfying
the `Bounded` condition is a torsor for B.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace BigTorsor

variable (P : BigTorsor D G)

/-- Reduction of structure group to a small closed subgroup. -/
structure Reduction where
  B : Piece G
  Q : Torsor D B.H
  embed {X : D.Test} : Q.obj X → P.obj X
  natural {X Y : D.Test} (f : X ⟶ Y) (s) : P.res f (embed s) = embed (Q.res f s)
  act {X : D.Test} (s : Q.obj X) (g) :
    embed (Q.act s g) = P.act (embed s) (B.inc.toContinuousMap.comp g)

variable (B : Piece G)
variable {C : D.Test} {c : VCover C} (p : (i : c.ι) → P.obj (c.Y i))

private def Good (s : P.obj X) : Prop :=
  Locally X (fun Y f => ∃ (i : c.ι) (a : Y ⟶ c.Y i), P.Near B (P.res a (p i)) (P.res f s))

private theorem good_chart (i : c.ι) (a : X ⟶ c.Y i) :
    Good P B p (P.res a (p i)) :=
  Locally.all fun _ f => ⟨i, f ≫ a, by rw [P.res_comp]; exact Near.refl P B _⟩

section

variable {P B p} {s t : P.obj X}

private theorem good_res (hs : Good P B p s) (f : Y ⟶ X) :
    Good P B p (P.res f s) :=
  (Locally.pull hs f).mono (fun _ _ h => by rw [← P.res_comp]; exact h)

private theorem good_local
    (hs : Locally X (fun _ f => Good P B p (P.res f s))) :
    Good P B p s :=
  hs.bind fun _ _ h => Locally.mono h (fun _ _ h => by rw [P.res_comp]; exact h)

private theorem good_act (hs : Good P B p s) (g : C(X.base.space, B.H)) :
    Good P B p (P.act s (B.inc.toContinuousMap.comp g)) := by
  have h : P.Near B s (P.act s (B.inc.toContinuousMap.comp g)) := by
    intro x; rw [P.coord_act]; exact B.inc_mem _
  exact Locally.mono hs fun _ f ⟨i, a, e⟩ => ⟨i, a, e.trans (h.res f)⟩

private theorem good_near [IsSite D] (h : P.Bounded B p)
    (hs : Good P B p s) (ht : Good P B p t) : P.Near B s t :=
  Near.of_locally ((Locally.and hs ht).mono fun _ _ ⟨⟨i, a, hi⟩, ⟨j, b, hj⟩⟩ =>
    hi.symm.trans ((h i j a b).trans hj))

end

private def sub : D.Psh where
  obj X := {s : P.obj X.unop // Good P B p s}
  map f := ↾fun s => ⟨_, good_res s.property f.unop⟩
  map_id _ := by ext; exact P.res_id _
  map_comp _ _ := by ext; exact P.res_comp ..

variable [IsSite D]

private theorem sub_sheaf : Presheaf.IsSheaf D.J (sub P B p) := by
  rw [isSheaf_iff_basic]
  intro X d s h
  obtain ⟨t, ht, hu⟩ := isSheaf_iff_basic.mp P.isSheaf d (fun i => (s i).val)
    (fun i j Z a b e => congrArg Subtype.val (h i j Z a b e))
  change ∀ i, P.res (d.f i) t = (s i).val at ht
  have : Good P B p t := good_local (d.covering.locally (fun i _ a => by
    rw [P.res_comp, ht]; exact good_res (s i).property a))
  exact ⟨⟨t, this⟩, fun i => Subtype.ext (ht i),
    fun y h => Subtype.ext (hu y.val fun i => congrArg Subtype.val (h i))⟩

private def small (h : P.Bounded B p) (r : (X : D.Test) → X ⟶ C) :
    Torsor D B.H where
  presheaf := sub P B p
  isSheaf := sub_sheaf P B p
  act s g := ⟨_, good_act s.property g⟩
  natural _ _ _ := Subtype.ext (P.res_act ..)
  act_one {X} s := Subtype.ext (by
    change P.act s.val (B.inc.toContinuousMap.comp 1) = s.val
    have : B.inc.toContinuousMap.comp (1 : C(X.base.space, B.H)) = 1 :=
      ContinuousMap.ext fun _ => map_one B.inc
    rw [this, P.act_one])
  act_mul s g g' := Subtype.ext (by
    have : B.inc.toContinuousMap.comp (g * g') =
        B.inc.toContinuousMap.comp g * B.inc.toContinuousMap.comp g' :=
      ContinuousMap.ext fun _ => map_mul B.inc _ _
    exact (congrArg (P.act s.val) this).trans (P.act_mul ..))
  regular s := by
    constructor
    · intro a b e
      have e : B.inc.toContinuousMap.comp a = B.inc.toContinuousMap.comp b :=
        (P.regular s.val).1 (congrArg Subtype.val e)
      exact ContinuousMap.ext fun x => B.inj (DFunLike.congr_fun e x)
    · intro t
      obtain ⟨g, hg⟩ := B.lift (P.coord s.val t.val) (good_near h s.property t.property)
      exact ⟨g, Subtype.ext ((P.act_eq_iff ..).mpr (ContinuousMap.ext hg))⟩
  inhabit X := (locally_lift c (r X)).mono fun _ _ ⟨i, a, _⟩ =>
    ⟨⟨_, good_chart P B p i a⟩⟩

/-- Reduce to a small closed subgroup. -/
theorem reduce [T2Space G] (net : HasNet D) :
    Nonempty P.Reduction := by
  obtain ⟨w⟩ := net
  obtain ⟨c, hc⟩ := (P.inhabit w.C).vcover
  let p (i : c.ι) : P.obj (c.Y i) := (hc i).some
  obtain ⟨B, h⟩ := P.exists_bounded w p
  exact ⟨{
    B := B
    Q := small P B p h w.r
    embed := Subtype.val
    natural _ _ := rfl
    act _ _ := rfl }⟩

end BigTorsor
end OAI.NumberTheory.Langlands.FundamentalCurve.Large
