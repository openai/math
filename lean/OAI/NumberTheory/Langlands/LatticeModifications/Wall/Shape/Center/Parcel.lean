module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Delivery

/-!
# Delivery of graded WT coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG AG.Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E]
  {c : S.Center}

open Slice

namespace Shoot

omit [Good (pt R.k)]

variable {Y : Space R.k} {g : Y ⟶ c.carpet} (s : c.Shoot g)

abbrev LabelPath (a : ℕ) := s.X ⟶ bounded R.p R.k R.σ c.profile.word a

def Traces {a} (p : s.LabelPath a) : Prop :=
  (p ≫ bounded.ι ..) ≫ marked.forget .. = s.tile ≫ c.a.tileChain ..

lemma orient_degree [FlatBasic R.k] {m} (h : BFlat Y.toPt m) :
    s.orient.HasDegree (-m : ℤ) := by
  rw [← add_zero (- (m : ℤ))]
  exact h.degree.thenAs s.cover.op_degree rfl

variable {z : c.Quill}

def curlClass (s : c.Shoot (c.pleat z)) (e : c.profile.Aux → ℕ) :=
  soak s.orient (A.pull s.toCenter (c.curl z e))

lemma curl_degree [FlatBasic R.k] [ChernAPI R.k]
    (s : c.Shoot (c.pleat z)) (h : BFlat (c.trim z).C.toPt z.m) (e) :
    (s.curlClass e).HasDegree (-(z.m : ℤ) + ∑ i, (e i : ℤ)) := by
  refine (s.orient_degree h).thenAs (Op.HasDegree.pull ?_ _) (Category.id_comp _)
  unfold curl
  apply Op.HasDegree.pull
  induction Finset.univ (α := c.profile.Aux) using Finset.induction_on with
  | empty => simpa using Op.HasDegree.one (X := c.loft)
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine Op.HasDegree.mul ?_ ih
    unfold panels
    simpa using (c1_degree _).pow (e i)

/-- The leg width on the center is *minus* chain H on this path (the convention
where chain H uses the active quotient from the start lattice). -/
lemma leg_width [ChernAPI R.k]
    (s : c.Shoot (c.pleat z)) (i : c.profile.Leg) :
    A.pull s.toCenter (A.pull (c.trim z).ι (c.panels (c.idx (.inl i)))) =
      -A.pull (s.tile ≫ c.a.tileChain ..) (chain.H _ _ _ i) := by
  let L := c.a.ruff R.k i
  have h : A.pull (s.toCenter ≫ c.pleat z) (c1 L) = c.a.tint _ _ s.tile i := by
    rw [← s.square, A.pull_comp, s.silk.tint i, Mosaic.pull_tint]
    rfl
  unfold pleat at h
  rw [A.pull_comp,A.pull_comp] at h
  have e := congrFun c.pull_leg i
  rw [Function.comp_apply,leg] at e
  rw [e,lining,Mosaic.tint] at h
  rw [idx_apply]
  split at h
  · rwa [map_neg,map_neg,neg_eq_iff_eq_neg] at h
  · rwa [map_neg] at h

end Shoot

variable
  [ChainOrientation R.p R.k R.n R.E]
  [MarkActionLaws R.p R.k R.n R.E]
  [MarkProper R.p R.k R.n R.E]

structure Parcel (c : S.Center) : Prop where
  marker {z : c.Quill} {q : c.Ink} {v : c.Pavilion}
      (j : c.Jamboree z v q) (spec : c.Spec z q) (s : c.Shoot (c.pleat z)) :
    ∃ (a : ℕ) (p : s.LabelPath a), BProper p ∧ s.Traces p ∧
      ∀ {e}, e ≤ c.profile.dim →
        let d := c.profile.dim - e
        let x := (s.curlClass d).post p rfl
        x.HasDegree (-(z.m : ℤ) + ∑ i, (d i : ℤ)) ∧
          ∀ (D : Setting R) (u),
            MarkCH.act D.wtRep (j.flare.made e) (MarkCH.std D.wtRep u) =
              MarkCH.inject D.wtRep x u
  bare [S.NoAux] (k : c.Chronicle) (s : c.Shoot (𝟙 _)) :
    ∃ (a : ℕ) (p : s.LabelPath a), BProper p ∧ s.Traces p ∧
      let x := s.orient.post p rfl
      x.HasDegree (-(c.a.dim : ℤ)) ∧
        ∀ (D : Setting R) (u) (e),
          MarkCH.act D.wtRep (k.flare.made e) (MarkCH.std D.wtRep u) =
            MarkCH.inject D.wtRep x u

lemma Delivery.parcel [ProperCancel (Space R.k)] [FlatBasic R.k] [ChernAPI R.k]
    (d : c.Delivery) (carpetFlat : BFlat c.carpet.toPt c.a.dim)
    (markerFlat : ∀ z : c.Quill, BFlat (c.trim z).C.toPt z.m) :
    c.Parcel where
  marker j spec s := by
    obtain ⟨pr,g,h,a⟩ := d.marker j spec s
    obtain ⟨l,b⟩ := MarkProper.mapsBounded pr g
    refine ⟨l,bounded.lift b,proper_via pr (MarkProper.proper ..) rfl,?_,?_⟩
    · rwa [Shoot.Traces,bounded.lift_ι]
    · intro e he
      refine ⟨(s.curl_degree (markerFlat _) _).post _, ?_⟩
      intro D u
      rw [MarkCH.inject_post _ _ pr, bounded.lift_ι]
      exact a D u he
  bare k s := by
    obtain ⟨pr,g,h,a⟩ := d.bare k s
    obtain ⟨l,b⟩ := MarkProper.mapsBounded pr g
    refine ⟨l,bounded.lift b,proper_via pr (MarkProper.proper ..) rfl,?_,
      (s.orient_degree carpetFlat).post _,?_⟩
    · rwa [Shoot.Traces,bounded.lift_ι]
    intro D u e
    rw [MarkCH.inject_post _ _ pr, bounded.lift_ι]
    exact a D u e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
