module

public import OAI.NumberTheory.Langlands.AG.Section
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Edge
public import OAI.NumberTheory.Langlands.AG.LocalPush
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill

/-! ## Filament -/

@[expose] public noncomputable section

open AG Space _root_.CategoryTheory

variable {k : Type} [Field k]

abbrev Cord (k : Type) [Field k] := (QC.unit (pt k)).total

abbrev tip (k : Type) [Field k] : pt k ⟶ Cord k :=
  (0 : (QC.unit (pt k)).Sec).toTotal

variable {X : Space k}

def strand (s : (QC.unit X).Sec) : X ⟶ Cord k :=
  s.toTotal ≫ QC.totalPull (toPt X) (QC.unit _)

lemma tip_sq (X : Space k) : IsPullback (toPt X) (0 : (QC.unit X).Sec).toTotal
    (tip k) (QC.totalPull (toPt X) (QC.unit _)) :=
  .of_bot (.id_vert _) rfl (QC.isPullback_total ..)

lemma strand_sq (s : (QC.unit X).Sec) :
    IsPullback (toPt _) s.zeros.ι (tip k) (strand s) :=
  s.zeros_pb.paste_horiz (tip_sq X)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatAPI k] [TotalChowAPI k]

lemma snip (s : (QC.unit X).Sec) :
    (needle (flatOp (toPt (Cord k))) _).base (strand_sq s) = euler s := by
  have hs := TotalChowAPI.smooth (QC.unit_isLine (pt k))
  have h := hs.strong.divide_base (hs.rep.of_section (QC.Sec.toTotal_proj 0))
    (QC.Sec.toTotal_proj 0) (QC.isPullback_total (toPt X) _)
    (tip_sq X) (QC.Sec.toTotal_proj 0) (.id_vert _) (Op.unit _)
  rw [flatOp_base hs.flat, Op.unit_base] at h
  change (needle (flatOp (toPt (Cord k))) _).base (tip_sq X) = zeroEuler (QC.unit X) at h
  erw [euler, ← h, Op.base_base]
  rfl

variable [CarrierAPI k] [CycleAPI k]

lemma zeros_pin (s : (QC.unit X).Sec) :
    eulerAt s s.zeros.ι = euler s := by
  have h : ClosedImm s.zeros.ι :=
    QC.Line.closedImm_secZeros ⟨_,QC.unit_isLine X⟩ s
  apply h.carries.post_injective
  dsimp only
  rw [eulerAt_map (QC.unit_isLine _) s h.carries le_rfl]
  exact eulerOn_of s le_rfl

variable [ChowModelAPI k] [LocalDegreeAPI k] [Good (pt k)] [ChowPointAPI k]
  [Good X] {Y W : Space k} [Good Y] [Good W]

omit [TotalChowAPI k] [LocalDegreeAPI k] [ChowPointAPI k] in
lemma knot_unpush {f : X ⟶ Y} {i : W ⟶ X} (hi : ClosedImm i)
    {x : pt k ⟶ X} (w : pt k ⟶ W) (hw : w ≫ i = x)
    {z : CH W} {b : CH Y} {d : ℤ} (hb : Duality b d)
    {q} (h : Knot f x (push i z) b q) :
    Knot (i ≫ f) w z b q := by
  subst x
  have hin := hi.pt.injective
  have hh : IsolatedAt i w :=
    ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ e => hin e⟩
  refine ⟨hh.comp h.1, ?_⟩
  rw [← localDegree_push_one hi.carries.proper h.1 w rfl
    (fun a e => hin (e.trans (bpt_comp ..))) _ hb, h.2]

variable {V : Space k} [Good V]

lemma knot_wire {u : Y ⟶ Cord k} {v : Y ⟶ V}
    (t : Rect u v) {n} (hv : BSmooth (toPt V) n)
    {f : X ⟶ Y} (s : (QC.unit X).Sec) (ef : strand s = f ≫ u)
    {i : W ⟶ X} (hi : ClosedImm i) (hr : Reduced W)
    (e : Set.range (ptMap i) = s.zeroSet)
    {x : pt k ⟶ X} (w : pt k ⟶ W) (hw : w ≫ i = x)
    {z q} (h : Knot f x z (fundamental _) q) :
    Knot (i ≫ f ≫ v) w ((eulerAt s i).eval z) (fundamental _) q := by
  have hz : ClosedImm s.zeros.ι :=
    QC.Line.closedImm_secZeros ⟨_,QC.unit_isLine X⟩ s
  obtain ⟨l,hl⟩ := hz.exists_lift hr i e.le
  have lc : ClosedImm l := ClosedImm.of_comp (by rwa [hl]) hz.affine.separated
  have sq := strand_sq s
  rw [ef] at sq
  have hu : BSmooth (toPt (Cord k)) 1 := TotalChowAPI.smooth (QC.unit_isLine _)
  have := hz.carries.proper.rep.source
  have hbox : flatOp (toPt Y) = boxOp t (flatOp _) (flatOp _) := by
    rw [boxOp, flatOp_base hv.flat]
    exact (flatOp_thenAs hu.flat (hv.flat.base t.flip) _).symm
  rw [fundamental, hbox,
    knot_row t sq hu.strong hv.strong (w ≫ l) (by rw [Category.assoc, hl, hw])] at h
  have he := eulerAt_post (QC.unit_isLine _) s hi.carries e.ge hz.carries le_rfl l hl
  revert sq h
  rw [← ef]
  intro sq h
  rw [snip, ← zeros_pin, ← he,
    Op.post_eval _ lc.carries.proper hz.carries.proper.rep] at h
  have hw' := knot_unpush lc w rfl hv.duality h
  rwa [← Category.assoc, hl] at hw'

end

/-! ## Unspool -/

@[expose] public noncomputable section

open AG Space Wall Ground _root_.CategoryTheory

variable {G : Ground} {ι κ σ : Type}

def peek (a : ι) : G.unitFlat ι ⟶ Cord G.k where
  app x := ⟨(),x.2 a⟩
  naturality _ _ := rfl

lemma peek_sq (a : ι) (j : κ → ι) (hj : Function.Injective j)
    (hr : Set.range j = {a}ᶜ) : Rect (peek (G := G) a) (G.pick j) := by
  classical
  have ne (k) : j k ≠ a := by
    show j k ∈ ({a} : Set ι)ᶜ
    rw [← hr]; exact Set.mem_range_self k
  refine isPullback_of_app (Subsingleton.elim ..) ?_ ?_
  · intro A x y l r
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases h : k = a
    · subst k
      exact congrArg (fun z : Cord G.k A => (z.2 : A)) l
    have : k ∈ Set.range j := by rw [hr]; exact h
    obtain ⟨k,rfl⟩ := this
    exact congrFun (congrArg Prod.snd r) k
  · intro A x y _
    refine ⟨((), Function.extend j y.2 (fun _ => x.2)), ?_, Prod.ext rfl ?_⟩
    · change (⟨(),Function.extend j y.2 (fun _ => x.2) a⟩ : Cord G.k A) = x
      simp [Function.extend, ne]
      rfl
    · exact funext fun k => hj.extend_apply y.2 (fun _ => x.2) k

lemma pick_iso (j : κ → ι) (hj : Function.Bijective j) : IsIso (G.pick j) := by
  let e := Equiv.ofBijective j hj
  refine ⟨G.pick e.symm, ?_, ?_⟩
  · exact hom_ext fun _ x => Prod.ext rfl (funext fun k => congrArg x.2 (e.apply_symm_apply k))
  · exact hom_ext fun _ x => Prod.ext rfl (funext fun k => congrArg x.2 (e.symm_apply_apply k))

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)] [Basis G]
  [FlatAPI G.k] [ChowPointAPI G.k] [LocalDegreeAPI G.k]
  {X : Space G.k} [Good X] [Fintype ι] [Fintype κ]

lemma knot_pick {f : X ⟶ G.unitFlat ι} {x : pt G.k ⟶ X}
    {z q} (h : Knot f x z (fundamental _) q)
    (j : κ → ι) (hj : Function.Bijective j) :
    Knot (f ≫ G.pick j) x z (fundamental _) q := by
  have a := Basis.ordinary (G := G) ι
  have b := Basis.ordinary (G := G) κ
  have := a.rep.source
  have := b.rep.source
  have := pick_iso (G := G) j hj
  have l := OpenImm.of_isIso (G.pick j)
  have r : IsolatedAt (G.pick j) (x ≫ f) :=
    ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ h => l.pt.injective h⟩
  have eval : (flatOp (G.pick j)).eval (fundamental _) = fundamental _ := by
    unfold fundamental
    rw [← Op.thenAs_eval _ _ (show _ = toPt _ from Subsingleton.elim ..) l.bsmooth.rep,
      flatOp_thenAs b.flat l.bsmooth.flat]
  refine ⟨h.1.comp r, ?_⟩
  have e := localDegree_open l (x ≫ f) b.duality
  rw [eval] at e
  rw [localDegree_comp h.1 r _ a.duality b.duality, e, mul_one]
  exact h.2

end

/-! ## Coil -/

@[expose] public noncomputable section

open AG Space Wall _root_.CategoryTheory

variable (σ : Type) (d : ℕ)

abbrev Coil (n : ℕ) := σ ⊕ {m : Fin d // n ≤ m.val}

def kept (n : ℕ) : Coil σ d n → σ ⊕ Fin d :=
  Sum.map id Subtype.val

lemma kept_all : Function.Bijective (kept σ d 0) := by
  constructor
  · rintro (x|x) (y|y) <;> simp [kept]
    exact fun h => Subtype.ext h
  · rintro (x|x)
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr ⟨x,Nat.zero_le _⟩,rfl⟩

lemma kept_last : Function.Bijective (Sum.inl : σ → Coil σ d d) := by
  refine ⟨Sum.inl_injective, ?_⟩
  rintro (x|⟨x,h⟩)
  · exact ⟨x,rfl⟩
  · omega

def notch (n : ℕ) : Coil σ d (n + 1) → Coil σ d n :=
  Sum.map id (fun m => ⟨m.1,le_of_lt m.2⟩)

variable {d} (m : Fin d)

abbrev prong : Coil σ d m := .inr ⟨m,le_rfl⟩

lemma spool (G : Ground) :
    Rect (peek (prong σ m)) (G.pick (notch σ d m)) := by
  apply peek_sq
  · rintro (x|x) (y|y) <;> simp [notch]
    exact fun h => Subtype.ext h
  ext x
  change (∃ y, _ = x) ↔ x ≠ prong σ m
  constructor
  · rintro ⟨y|⟨y,h⟩,rfl⟩ e
    · cases e
    · have : y = m := congrArg Subtype.val (Sum.inr.inj e)
      omega
  · intro h
    rcases x with x|⟨x,hx⟩
    · exact ⟨.inl x,rfl⟩
    have ne : x ≠ m := fun e => h (congrArg Sum.inr (Subtype.ext e))
    exact ⟨.inr ⟨x,by omega⟩,rfl⟩

lemma spool_next (G : Ground) :
    G.pick (kept σ d m) ≫ G.pick (notch σ d m) = G.pick (kept σ d (m.val+1)) :=
  hom_ext fun _ _ => Prod.ext rfl (funext fun i => by cases i <;> rfl)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
