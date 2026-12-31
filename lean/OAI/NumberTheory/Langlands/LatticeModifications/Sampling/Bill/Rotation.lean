module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Edge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.AG.ChowLocalization
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Mix

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill

/-! ## Fold -/

/-! Comparing orientations of open perfected coordinate charts sharing one face. -/

@[expose] public noncomputable section

open AG Space Wall Ground _root_.CategoryTheory

variable {G : Ground} [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  {A B : Type} {X : Space G.k}

def tack (a : pt G.k ⟶ G.meadow A) : Op a :=
  needle (G.meadowOp A) a

structure Fold (α : AbsOp X) (u : X ⟶ G.meadow A) (v : X ⟶ G.meadow B) : Prop where
  strong : ∃ d, α.Strong d
  gen [Good (pt G.k)] : Function.Surjective α.eval
  plane {W : Space G.k} {i : W ⟶ X} {a : pt G.k ⟶ G.meadow A}
    (t : IsPullback (toPt _) i a u) :
    OpenImm (i ≫ v) ∧ α.chain ((tack a).base t) = G.chartOp B (i ≫ v)

variable [Basis G] [Fintype A]

variable {u u' : X ⟶ G.meadow A} {v v' : X ⟶ G.meadow B}
  {α β : AbsOp X} {a : pt G.k ⟶ G.meadow A} {W : Space G.k} {i : W ⟶ X}

lemma tack_same (h : Fold α u v) (h' : Fold α u' v')
    (t : IsPullback (toPt _) i a u) (t' : IsPullback (toPt _) i a u')
    (e : i ≫ v = i ≫ v') : (tack a).base t = (tack a).base t' := by
  obtain ⟨d,hd⟩ := h.strong
  apply hd.cancel ((section_rep _ (G.meadow_strong A).rep).base t)
    (show _ = toPt W from Subsingleton.elim ..)
  change α.chain _ = α.chain _
  rw [(h.plane t).2, (h'.plane t').2, e]

variable [FlatAPI G.k]

lemma chart_strong (hu : OpenImm u) :
    ∃ d, (G.chartOp _ u).Strong d :=
  ⟨_, (G.meadow_strong A).thenAs hu.bsmooth.strong _⟩

omit [FlatAPI G.k] in
lemma chart_lift [FlatCyclesAPI G.k] (hu : OpenImm u)
    [Good (pt G.k)] : Function.Surjective (G.chartOp _ u).eval := by
  have hom := G.meadow_homotopy A
  have := hom.rep.source
  have := hu.bsmooth.rep.source
  have := hu.mono
  intro x
  obtain ⟨y,rfl⟩ := flat_surjective hu.bsmooth.flat x
  obtain ⟨z,rfl⟩ := hom.bijective.eval.2 y
  exact ⟨z, Op.thenAs_eval _ _ _ hu.bsmooth.rep _⟩

lemma chart_exact [Good (pt G.k)] (hu : OpenImm u) (x : pt G.k ⟶ X) :
    Function.Injective (G.chartOp _ u).eval := by
  obtain ⟨d,h⟩ := chart_strong hu
  have := h.rep.source
  suffices Function.LeftInverse (needle (G.chartOp _ u) x).eval (G.chartOp _ u).eval from
    this.injective
  intro z
  rw [← Op.thenAs_eval _ _ (show _ = toPt _ from Subsingleton.elim ..) (section_rep _ h.rep)]
  exact (congrArg (fun f => f.eval z) (pierce h x)).trans (Op.unit_eval z)

variable [Fintype B]

lemma orient_same [Good (pt G.k)] [ChowPointAPI G.k]
    (h : Fold α u v) (h' : Fold β u v')
    (t : IsPullback (toPt _) i a u)
    (e : i ≫ v = i ≫ v') (x : pt G.k ⟶ W) :
    α = β := by
  obtain ⟨d,hd⟩ := h.strong
  have := hd.rep.source
  have ri := (section_rep _ (G.meadow_strong A).rep).base t
  obtain ⟨z,hz⟩ := h.gen (β.eval (ptClass G.k))
  rw [← ofCH_eval_pt α, ← ofCH_eval_pt β, ← hz]
  congr 2
  apply chart_exact (h.plane t).1 x
  nth_rewrite 1 [e]
  rw [← (h'.plane t).2, ← (h.plane t).2]
  unfold Op.chain
  rw [Op.thenAs_eval _ _ _ ri, Op.thenAs_eval _ _ _ ri, hz]

open meadow

lemma fold [FlatCyclesAPI G.k] {I : Type} [Fintype I]
    {p : A → I} {q : B → I} (e : Function.Bijective (Sum.elim p q))
    {f : X ⟶ G.meadow I} (hf : OpenImm f)
    (hu : f ≫ reindex p = u) (hv : f ≫ reindex q = v) :
    Fold (G.chartOp _ f) u v := by
  subst u v
  refine ⟨chart_strong hf, fun {_} => chart_lift hf, fun t => ?_⟩
  refine ⟨hf.base (row_base (G.meadowSquare e) t).flip, ?_⟩
  rw [chartOp, G.meadow_split e]
  exact pin_side _ _ (G.meadow_strong A) (G.meadow_strong B).rep hf.bsmooth.flat _

end

/-! ## Rotation -/

@[expose] public noncomputable section

open AG Space Wall Shape _root_.CategoryTheory

lemma sum_bij {ι κ σ : Type} (e : ι ⊕ κ ≃ σ) :
    Function.Bijective (Sum.elim (e ∘ Sum.inl) (e ∘ Sum.inr)) := by
  convert e.bijective using 1
  funext i; cases i <;> rfl

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]
  (x : S.atlas l (baseAlg R.k))

abbrev reedY := billowAtlas x ≫ wing x

abbrev reedX := billowAtlas x ≫ rung x

lemma return_rise {A} (v : billow x A) (h : (squall x).app v = fun _ => 0) :
    (billowRise x).app v.1 = v := by
  have := (bill_open x).mono
  exact Prod.ext rfl (app_injective (billReed x) ((squall_rise ..).trans h.symm))

lemma sq_squall :
    IsPullback (toPt _) (billowRise x) (R.meadowZero _) (squall x) :=
  isPullback_of_app (hom_ext fun _ z => (squall_rise x z).symm)
    (fun _ _ _ _ h => congrArg Prod.fst h)
    (fun _ _ v e => ⟨v.1,rfl,return_rise x v e.symm⟩)

lemma sq_reed :
    IsPullback (toPt _) (billowRise x) (R.meadowZero _) (reedY x) :=
  isPullback_of_app (hom_ext fun _ z => ((wing_squall_zero ..).mpr (squall_rise x z)).symm)
    (fun _ _ _ _ h => congrArg Prod.fst h)
    (fun _ _ v e => ⟨v.1,rfl,return_rise x v ((wing_squall_zero ..).mp e.symm)⟩)

def bridge : billow x ⟶ R.meadow (S.Rung ⊕ S.Wing l) :=
  prod.lift (reedX x) (squall x) ≫ parcel (.refl _)

lemma bridge_open : OpenImm (bridge x) :=
  (squall_open x).comp (OpenImm.of_isIso _)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def oldOp := R.chartOp _ (billowAtlas x ≫ reeds x)

def linkOp := R.chartOp _ (bridge x)

def newOp := R.chartOp _ (scan x)

variable [R.toGround.Basis] [FlatAPI R.k] [FlatCyclesAPI R.k]
  [Good (pt R.k)] [ChowPointAPI R.k]

lemma crossing : oldOp x = linkOp x := by
  have l₁ : Fold (oldOp x) (reedX x) (reedY x) :=
    fold (sum_bij fullEquiv) ((billow_open x).comp (reeds_open x)) rfl rfl
  have l₂ : Fold (linkOp x) (reedX x) (squall x) :=
    fold (sum_bij (.refl _)) (bridge_open x) rfl rfl
  have h : billowRise x ≫ reedX x = 𝟙 _ :=
    hom_ext fun _ z => riser_rung x z
  let z := R.meadowZero S.Rung
  let W := pb z (reedX x)
  have t : IsPullback (toPt W) (pb.snd _ _) z (reedX x) := pb.isPullback ..
  apply orient_same l₁ l₂ t _ (pb.lift (𝟙 _) (z ≫ billowRise x) (by rw [Category.assoc,h];simp))
  exact hom_ext fun A y => wing_squall x y.1.2 y.2.symm

lemma mixed_face : Fold (oldOp x) (squall x) (reedX x) := by
  rw [crossing]
  exact fold (sum_bij (.sumComm _ _)) (bridge_open x) rfl rfl

lemma finish_scan : newOp x = oldOp x := by
  have l₃ : Fold (newOp x) (squall x) prod.fst :=
    fold (sum_bij (.sumComm _ _)) (scan_open x) rfl rfl
  exact orient_same l₃ (mixed_face x) (sq_squall x)
    (hom_ext fun _ z => (riser_rung x z).symm) (R.meadowZero _)

lemma tack_exchange :
    (tack _).base (sq_squall x) = (tack _).base (sq_reed x) := by
  have l₄ : Fold (oldOp x) (reedY x) (reedX x) :=
    fold (sum_bij ((Equiv.sumComm _ _).trans fullEquiv))
      ((billow_open x).comp (reeds_open x)) rfl rfl
  exact tack_same (mixed_face x) l₄ _ _ rfl

end

/-! ## RotationDegree -/

public section

open AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [R.toGround.Basis] [FlatAPI R.k] [FlatCyclesAPI R.k]
  [Good (pt R.k)] [ChowPointAPI R.k] [LocalDegreeAPI R.k]
  (x : S.atlas l (baseAlg R.k))

lemma knot_exchange {X : Space R.k} [Good X]
    (f : X ⟶ billow x) (y : pt R.k ⟶ X) (e : y ≫ f ≫ squall x = R.meadowZero _) (z q) :
    Knot (f ≫ squall x) y z ((R.meadowOp _).eval (ptClass _)) q ↔
      Knot (f ≫ reedY x) y z ((R.meadowOp _).eval (ptClass _)) q := by
  obtain ⟨u,_,hu⟩ := (sq_squall x).exists_lift (𝟙 _) (y ≫ f) (by simp [e])
  obtain ⟨W,i,j,t⟩ := obtain_pb (billowRise x) f
  obtain ⟨w,_,hw⟩ := t.exists_lift u y hu
  have s := t.paste_horiz (sq_squall x)
  have r := t.paste_horiz (sq_reed x)
  have ha := R.meadow_strong (S.Wing l)
  have := ha.rep.source
  have := ((section_rep _ ha.rep).base s).source
  rw [knot_needle s ha w hw, knot_needle r ha w hw]
  have h := tack_exchange x
  unfold tack at h
  erw [← Op.base_base _ (sq_squall x) t, ← Op.base_base _ (sq_reed x) t, h]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
