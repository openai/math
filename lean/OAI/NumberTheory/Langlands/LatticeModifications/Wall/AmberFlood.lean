module

public import OAI.NumberTheory.Langlands.Canopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberRise
public import OAI.NumberTheory.Langlands.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glimpse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bundle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws

/-!
# Two wings over a latch and forecasts from EO

Local geometry step for `Rise`, using the generalities of `OAI.NumberTheory.Langlands.Canopy` to
pull
EO identities to the counter window. We have passed to a home city with baseline above
the latch level and have a cell with a map into the latch model. The script at that
cell carries a Voucher. We want a deposit after further refinement.

Over the palette, work with the two-wing cover of
the twisted special fiber given by S (main wing) and Q (exceptional wing).
For a chosen color (postmark or none) on Q, pull the selected zone back
and **charge the corresponding part** of the Q stamp (Grip).
On its support we have a Paint thanks to Glimpse, hence by Mint's forecast
we get a Prediction giving a formula after further refinement.

In the creation case (maker), choose the cap itself (radius zero; one postmark),
and also use the Print (identity with Stamp factor) on S and the blank part of Q.
This controls the remaining charge and is crucial for the response even away from
the chosen component.

All line charges are compared in real Picard on the ambient spaces (`Folds`
on tent and cell) using glimmer lines (signed!) and the negative of the stamp
line of the Cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Ordnance

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
    {q : Eon} {a : ℕ}

abbrev Ordnance.Cell.pose {r : Reed S} (X : A.Cell r.layer) :=
  X.M.special.gdMap.trans r.openDry_equivariant.map

namespace Shape.Center.Latch

variable {c : S.Center} {n : ℕ+} (L : c.Latch A.T n)
    (h : q.Valid S a) (k : L.level ≤ q.l) {Z : Lug S L.level}

abbrev edge (j : Z.Hom L.M.lug) := (j.twist_equivariant (h.reed c.i Unit) k).map

abbrev left := L.edge h k L.cloak.qHom
abbrev right := L.edge h k L.cloak.sHom

variable {L h k}

lemma canopy_wing (j : Z.Hom L.M.lug) (closed : ClosedImm j.f)
    {W} (wc : IsClosed W) (ws : (Z.node h c.i k Unit).gd.Stable W) :
    GD.Wing (L.edge h k j) W :=
  ⟨(j.twist_equivariant _ _).cart_of_level rfl,j.twist_closed closed,wc,ws⟩

variable (L) {X : A.Cell (h.reed c.i Unit).layer} (x : X.Over L.M)

abbrev hang := (x.projToTwist_equivariant _ (.down (h.reed c.i Unit)) x.le).map

lemma hangs (j : Z.Hom L.M.lug) :
    GD.OverWing (L.hang x) (L.edge h x.le j) (Z.view h c.i x.le Unit).map X.pose := by
  let g := X.M.special.equivariant
  let r := h.reed c.i Unit
  change GD.OverWing _ _ _ (g.map.trans r.openDry_equivariant.map)
  rw [← g.gd_trans]
  exact Reframe.Equivariant.overWing _ _
    (Z.twist r x.le).equivariant _ (L.M.lug.twist r x.le).equivariant
    (j.twist_map ..) (x.proj_snd ..)

lemma wing_left {W : Set (L.Qnode h k).space.Pt}
    (wc : IsClosed W) (ws : (L.Qnode h k).gd.Stable W) :
    GD.Wing (L.left h k) W := canopy_wing _ L.cloak.q_closed wc ws

lemma wing_right : GD.Wing (L.right h k) Set.univ :=
  canopy_wing _ L.cloak.s_closed isClosed_univ (GD.stable_univ _)

variable {L x}
variable {W : Set (L.Qnode h k).space.Pt}

lemma grip_supp (b : A.Body) (g : L.Grip x W)
    (w : GD.Wing (L.left h k) W) :
    X.farm.supp g.fee = (w.patch (L.hang x)).set := by
  erw [g.fee_supp b,dryQ,L.cloak.zone_pull,preimage_pt_comp,x.projToTwist_swivel]
  rfl

lemma grip_loss (b : A.Body) (g : L.Grip x W)
    (w : GD.Wing (L.left h k) Wᶜ) :
    X.farm.supp ((n:ℕ) • VDivR.scalar _ - g.fee) ⊆
      (L.wing_right.patch (L.hang x)).set ∪ (w.patch (L.hang x)).set := by
  apply (L.cloak.loss_supp b g).trans
  erw [dryQ, ← Set.preimage_compl, L.cloak.zone_pull]
  let f := L.cloak.swap.Q.swivel (.down (h.reed c.i Unit)) k k
  rw [← Set.preimage_univ (f:=ptMap f),L.cloak.swap.zone_pull, ← Set.preimage_union,
    preimage_pt_comp,x.projToTwist_swivel, Set.preimage_union]
  exact Set.Subset.rfl

namespace Cut

variable {h : q.Valid S 0} (B : L.Cut h k)
    {X : A.Cell (h.reed c.i Unit).layer} {x : X.Over L.M}

def patch : L.cloak.Patch (h.reed c.i Unit) k (L.Qnode h k).cap :=
  ⟨B.d,B.part,B.supp⟩

/-- Recognition of the charge from the cut on the twist. -/
lemma charge (g : L.Grip x (L.Qnode h k).cap) :
    EPicR.pull (L.hang x) (-EPicR.cls B.d.L) = X.farm.cl g.fee := by
  obtain ⟨e,-⟩ := g.matches_patch (.down _) B.patch rfl
  rw [map_neg, EPicR.pull_cls, g.cl]
  exact congrArg Neg.neg (congrArg RealCoeff.of ((ELine.cls_eq_iff ..).mpr ⟨e.symm⟩))

lemma folds (j : Z.Hom L.M.lug) (g : L.Grip x (L.Qnode h k).cap) :
    GD.Folds (L.hang x) (L.edge h k j)
      (-EPicR.cls (B.d.pull (L.edge h k j)).L) (X.farm.cl g.fee) :=
  ⟨_,by rw [map_neg,EPicR.pull_cls]; rfl, B.charge g⟩

end Cut
end Shape.Center.Latch

omit [ReelBase R] in
lemma Shape.widthPrice_glimmer (j : S.Panel) :
    S.widthPrice (Regalia.kronecker j) = EPicR.cls (S.glimmerLine j) := by
  rw [widthPrice_signed_formula, Finset.sum_eq_single j]
  · rcases j with ⟨i,j|j⟩ <;>
      simp [glimmerLine, Regalia.kronecker, EPicR.cls]
  · rintro ⟨i,j'|j'⟩ _ ne <;> simp [Regalia.kronecker,ne]
  · simp

namespace Ordnance.Cell

omit [ReelBase R] in
lemma pose_focus {r : Reed S} (X : A.Cell r.layer) (h : 1 ≤ r.level)
    (h' : (1:ℕ∞) ≤ r.layer.level) :
    EPicR.pull (X.pose.trans (r.focus_equivariant h).map) =
      EPicR.pull (X.M.special.lowMap h') := by
  have e : (X.M.special.map ≫ r.openDry) ≫ r.focus h = X.M.special.low h' := by
    ext B x
    exact congrArg ((S.forget h').app) (r.dry_over _)
  rw [pose, Stage.gdMap, ← Reframe.Equivariant.gd_trans, ← Reframe.Equivariant.gd_trans]
  exact pull_eq_of_arr e (Reframe.Equivariant.gd_congr _ _ e)

lemma pose_facet (h : q.Valid S a) (i) (X : A.Cell (h.reed i Unit).layer)
    (j : S.Panel) :
    EPicR.pull X.pose (EPicR.cls (h.facet i j)) = X.farm.hrz (Regalia.kronecker j) := by
  have pos : (1:ℕ∞) ≤ (h.reed i Unit).layer.level :=
    WithTop.coe_le_coe.mpr (NeZero.pos q.l)
  erw [Eon.Valid.facet, ← EPicR.pull_cls, ← EPicR.pull_comp,
    X.farm.hrz_eq pos,S.widthPrice_glimmer]
  exact DFunLike.congr_fun (X.pose_focus (NeZero.pos q.l) pos) _

end Ordnance.Cell

namespace Shape.Center.Latch

lemma folds_facet {c : S.Center} {n : ℕ+} (L : c.Latch A.T n)
    {h : q.Valid S a} {X : A.Cell (h.reed c.i Unit).layer} (x : X.Over L.M)
    {Z : Lug S L.level} (j : Z.Hom L.M.lug) (t) :
    GD.Folds (L.hang x) (L.edge h x.le j)
        (EPicR.cls (Z.facet h c.i x.le t)) (X.farm.hrz (Regalia.kronecker t)) := by
  erw [← X.pose_facet,Lug.facet, ← EPicR.pull_cls]
  exact (L.hangs x j).folds _

end Shape.Center.Latch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open MvPolynomial Lab

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

namespace Shape.Center
variable (c : S.Center) (p : c.TintPoly) (e : c.Garnish)

lemma fringeDefect_name :
    c.fringeDefect p e * (-X none) =
      (c.cape p e).normal (X ∘ some) 0 -
      (c.cape p e).normal (X ∘ some) (-X none) := by
  rw [fringeDefect, mul_comm, ← mul_assoc, cape,
    Regalia.weave_normal,Regalia.weave_normal, ermine_normal,ermine_normal,
    ← sub_mul, Mosaic.normal_sub]
  congr 1
  exact (aeval_rename _ _ _).symm.trans (by rw [aeval_X_left]; rfl) |>.symm

end Shape.Center

namespace Counter

variable (Q : Counter S σ) (u : S.Panel → σ → ℝ)

abbrev horPane (t) := Q.hor (u t)

/-- Label the facets by horizontal widths, and label the extra (cut)
line by minus the fee direction. Hence the minus in `fringeDefect`. -/
def panePrism (v : Q.E) : Option S.Panel → (Q.ι → ℝ)
  | some t => Q.horPane u t
  | none => -Q.desk.v v

lemma aeval_horPane (p : Regalia S.Panel) :
    aeval (R := ℚ) (fun t => Q.desk.deriv (Q.horPane u t)) (p.normal MvPolynomial.X 0) =
      Q.npoly p u 0 := by
  rw [npoly_zero]
  simpa [Function.comp_def,horPane] using p.map_normal MvPolynomial.X
    (aeval (R := ℚ) (fun t => Q.desk.deriv (Q.horPane u t))).toRingHom 0

lemma aeval_panePrism (c : S.Center) (p : c.TintPoly) (e : c.Garnish) (v : Q.E) :
    aeval (R := ℚ) (fun t => Q.desk.deriv (Q.panePrism u v t)) (c.fringeDefect p e)
      * Q.desk.deriv (Q.desk.v v) =
      Q.npoly (c.cape p e) u 0 - Q.npoly (c.cape p e) u v := by
  let f := (aeval (R := ℚ) (fun t => Q.desk.deriv (Q.panePrism u v t))).toRingHom
  have eq : f (-MvPolynomial.X none) = Q.desk.deriv (Q.desk.v v) := by
    simp [f,panePrism,Desk.deriv]
  have eq' : f ∘ (MvPolynomial.X ∘ some) = fun t => Q.desk.deriv (Q.hor (u t)) := by
    ext1
    simp [f,panePrism,horPane]
  have g := congrArg f (c.fringeDefect_name p e)
  rw [map_mul,map_sub,Regalia.map_normal, Regalia.map_normal,
    eq,map_zero,eq'] at g
  rw [npoly_zero]
  exact g

end Counter
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
# Forecasts from the latch geometry
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dais

open AG GD Shape Mint

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
    {c : S.Center} {σ : Type} [Finite σ] {d : Dial S σ} {n : ℕ+}
    (L : c.Latch A.T n) (H : A.Dais d) {a l : ℕ}
    {Z : Lug S L.level} {u : S.Panel → σ → ℝ}

section

variable {q : Eon}

omit [Finite σ] in
lemma charge_facet (lift : d.Lifts u)
    {h : q.Valid S a} {X : A.Cell (h.reed c.i Unit).layer} (o : X.Over L.M)
    (j : Z.Hom L.M.lug) (t) :
    Folds (L.hang o) (L.edge h o.le j)
      (EPicR.cls (Z.facet h c.i o.le t)) ((H.Q X).H ((H.Q X).horPane u t)) := by
  rw [Counter.horPane,Counter.H_hor]
  change Folds _ _ _ (X.farm.hrz (d.width (u t)))
  rw [lift]
  exact L.folds_facet ..

variable {h : q.Valid S 0} {X : A.Cell (h.reed c.i Unit).layer} {o : X.Over L.M}
    (j : Z.Hom L.M.lug)
    (B : L.Cut h o.le)
    {v : (H.Q X).E} {g : L.Grip o (L.Qnode h o.le).cap}

lemma charge_cut (fee : (H.Q X).costs.eCost v = g.fee) :
    Folds (L.hang o) (L.edge h o.le j)
      (-EPicR.cls (B.d.pull (L.edge h o.le j)).L)
      ((H.Q X).H ((H.Q X).desk.v v)) := by
  rw [Counter.H_v,fee]
  exact B.folds j g

lemma charge_prism (fee : (H.Q X).costs.eCost v = g.fee) (lift : d.Lifts u) (t) :
    Folds (L.hang o) (L.edge h o.le j)
      (EPicR.cls (Z.prism h c.i o.le (B.d.pull (L.edge h o.le j)) t))
      ((H.Q X).H ((H.Q X).panePrism u v t)) := by
  cases t with
  | some t => exact H.charge_facet L lift o j t
  | none =>
    erw [Counter.panePrism,Lug.prism,map_neg,← neg_neg (EPicR.cls _)]
    exact (H.charge_cut L j B fee).neg

end

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Orientation R.k]

abbrev Predict {x : Years S a l} (X : A.Cell (x.station c.i)) [(H.city c.i a l).Flourishes] :=
  (H.city c.i a l).Predict (a:=x) X

/-- Middle stage: cell refining the latch, with script carrying a legend. -/
structure Awning {x : Years S a l} [(H.city c.i a l).Flourishes]
    (X : A.Cell (x.station c.i)) (u : S.Panel → σ → ℝ)
    (s : (H.Q X).desk.Script) (j : ℕ) (α : (x.here.node c.i Unit).E) where
  over : X.Over L.M
  forecast : (H.city c.i a l).Forecast (a:=x) X s j α
  lift : d.Lifts u
  bright : S.Bright l
  high : L.level ≤ l

variable {L H}

namespace Awning

section

variable {x : Years S a l} [(H.city c.i a l).Flourishes] {X : A.Cell (x.station c.i)}
    {s : (H.Q X).desk.Script} {j : ℕ} {α : (x.here.node c.i Unit).E}
    (r : H.Awning L X u s j α)

lemma blank
    (g : L.Grip r.over (L.Qnode x.here r.over.le).capᶜ)
    (wc : IsClopen (L.Qnode x.here r.over.le).cap) :
    H.Predict X s (X.farm.supp g.fee) 0 := by
  have w := L.wing_left wc.compl.isClosed (L.Qnode x.here r.over.le).stable.compl
  rw [L.grip_supp H.body g w]
  exact r.forecast.white (D:=L.cloak.Q.reel c.i a r.high Unit) (L.Qview _ _) w
    (L.hangs r.over _) (disjoint_compl_left)

variable [Subsingleton R.I] [ReelWarm R]

lemma win {W} (g : L.Grip r.over W)
    (wc : IsClosed W) (ws : (L.Qnode x.here r.over.le).gd.Stable W)
    {p : Regalia S.Panel}
    (paint : (L.Qnode x.here r.over.le).Paint W j
      ((L.Qview x.here r.over.le).pull α) (L.cloak.Q.facet x.here c.i r.over.le)
      (p.normal MvPolynomial.X 0)) :
    H.Predict X s (X.farm.supp g.fee) ((H.Q X).npoly p u 0) := by
  have w := L.wing_left wc ws
  rw [L.grip_supp H.body g w, ← (H.Q X).aeval_horPane]
  exact r.forecast.wing_paint
    (ReelWarm.lug L.cloak.adornQ c.i a r.bright r.high Unit)
    (L.cloak.Q.bundle c.i a r.high Unit)
    w (L.hangs r.over _) paint (H.charge_facet L r.lift r.over _)

end

variable [Subsingleton R.I] [ReelWarm R]
    {x : Years S 0 l} [(H.city c.i 0 l).Flourishes] {X : A.Cell (x.station c.i)}
    {s : (H.Q X).desk.Script} {j : ℕ} {α : (x.here.node c.i Unit).E}
    (r : H.Awning L X u s j α)
    {p : c.TintPoly} {e : c.Garnish} {v : (H.Q X).E}

lemma wing_defect {g : L.Grip r.over (L.Qnode x.here r.over.le).cap}
    (fee : (H.Q X).costs.eCost v = g.fee) (B : L.Cut x.here r.over.le)
    (k : Z.Hom L.M.lug) (adorn : Z.Adornment)
    {W} (w : Wing (L.edge x.here r.over.le k) W)
    (ink : (Z.node x.here c.i r.over.le Unit).Print W j
      ((Z.view x.here c.i r.over.le Unit).pull α)
      (B.d.pull (L.edge x.here r.over.le k))
      (Z.prism x.here c.i r.over.le (B.d.pull (L.edge x.here r.over.le k)))
      (c.fringeDefect p e)) :
    H.Predict X s (w.patch (L.hang r.over)).set
      ((H.Q X).npoly (c.cape p e) u 0 - (H.Q X).npoly (c.cape p e) u v) := by
  rw [← (H.Q X).aeval_panePrism]
  exact r.forecast.wing_print
    (ReelWarm.lug adorn c.i 0 r.bright r.high Unit) (Z.bundle ..)
    w (L.hangs r.over _) ink (H.charge_prism L k B fee r.lift) (H.charge_cut L k B fee)

lemma maker [FloorAPI R.k] [ReelLegend R]
    {ξ : S.Scroll c.i 0} (r : H.Awning L X u s j (x.here.legend c.i e ξ))
    {B : L.Cut x.here r.over.le}
    (showing : B.Shows ξ p e j)
    (wc : IsClopen (L.Qnode x.here r.over.le).cap)
    (g : L.Grip r.over (L.Qnode x.here r.over.le).cap) :
    H.Returns (c.cape p e) u True n s g.fee := by
  have stable := (L.Qnode x.here r.over.le).stable
  apply returns
  refine Counter.Battalion.later_deposit g.eff (L.cloak.below H.body g)
    (add_sub_cancel ..) (r.win g wc.isClosed stable showing.hit) ?_
  intro _ v fee
  have w := L.wing_left wc.compl.isClosed stable.compl
  have hQ := r.wing_defect fee B L.cloak.qHom L.cloak.adornQ w showing.miss
  have hS := r.wing_defect fee B L.cloak.sHom L.cloak.adornS L.wing_right showing.strict
  exact (Counter.Battalion.Predict.union hS hQ).mono (L.grip_loss H.body g w)

end Awning

omit [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Orientation R.k] in
lemma sees
    {x : Years S a l} [(H.city c.i a l).Flourishes] {X : A.Cell (x.station c.i)}
    {o : X.Over L.M} {W} (g : L.Grip (k:=o.le) o W)
    {s : (H.Q X).desk.Script} {p : Regalia S.Panel}
    (win : H.Predict X s (X.farm.supp g.fee) ((H.Q X).npoly p u 0)) :
    H.Returns p u False n s g.fee :=
  returns <| Counter.Battalion.later_deposit g.eff (L.cloak.below H.body g)
    (add_sub_cancel ..) win False.elim

variable (H) [Subsingleton R.I] [ReelWarm R] [ReportAPI.{1} R] [ReelLegend R]
    {witness : ∀ {a}, R.Seal a → S.Scroll c.i a → c.TintPoly → Prop}
    {order : c.TintPoly → S.Scroll c.i 0}

lemma tint_maker [FloorAPI R.k] [PostmarkAPI R.p R.k R.n R.E]
    (lift : d.Lifts u) (gl : L.Glimpse @witness order)
    {p : c.TintPoly} {e : c.Garnish} {j : ℕ}
    (deg : p = 0 ∨ ∃ i : ℕ, p.IsHomogeneous i ∧ j = c.a.dim + i + ∑ t, e t)
    (z : R.Seal 0) :
    H.Tint L j e (order p) (c.cape p e) True u (some z) := by
  intro l _ x X o s bright high voucher
  obtain ⟨B,showing⟩ := gl.exhibit x.here o.le
  obtain ⟨v,-⟩ := gl.sight x.here o.le
  refine ⟨v,?_⟩
  have ex := v.grip o H.body (some z)
  rw [v.window_zero] at ex ⊢
  obtain ⟨g⟩ := ex
  exact ⟨g,Awning.maker
    ⟨o,(H.city c.i 0 l).forecast voucher, lift,bright,high⟩
    (showing p e j deg) v.cap g⟩

lemma tint_train
    (lift : d.Lifts u) (gl : L.Glimpse @witness order)
    {i : ℕ} {ξ : S.Scroll c.i a}
    (deg : ξ.HasDegree ((i : ℤ) - wordDim c.profile.word))
    (e : c.Garnish)
    {p : c.TintPoly} (hom : p.IsHomogeneous i)
    {z : Option (R.Seal a)} (w : z.elim (p = 0) (fun z => witness z ξ p)) :
    H.Tint L (i + ∑ t, e t) e ξ (c.train p e) False u z := by
  intro l _ x X o s bright high voucher
  obtain ⟨v,paint⟩ := gl.sight x.here o.le
  obtain ⟨g⟩ := v.grip o H.body z
  let r : H.Awning L X u s (i + ∑ t, e t) (x.here.legend c.i e ξ) :=
    ⟨o,(H.city c.i a l).forecast voucher, lift,bright,high⟩
  refine ⟨v,g,sees g ?_⟩
  cases z with
  | none =>
    change p = 0 at w
    rw [Counter.npoly_zero, Center.train,Regalia.fringe_normal,
      Center.tensor_eval,w,map_zero,zero_mul]
    exact r.blank g v.cap
  | some z =>
    apply r.win (p:=c.train p e) g (v.clopen z).isClosed (v.stable z)
    have id : (c.train p e).normal MvPolynomial.X 0 = c.tensor p e := by
      rw [Center.train,Regalia.fringe_normal,MvPolynomial.aeval_X_left_apply]
    simp only [id]
    exact paint z ξ p i deg w hom e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dais
