module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuselage
public import OAI.NumberTheory.Langlands.Substrate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ChangeLaw.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.ReedStack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Slipstream
public import OAI.NumberTheory.Langlands.AG.ClipTether
import OAI.NumberTheory.Langlands.AG.RatFin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-! # Reducing a mask payout to bottom-level intersection -/

/-! ## HeightMask: Climbing for masked costs

For cycles on the exceptional support (lug Q) times payload at the
base level, apply `spTether` to layer `O`. The cup price of the result,
at the layer-reading rate and masked to where the selector for `U`
holds, is exactly raw price times `ν.amount U`.
-/

open OAI.NumberTheory.Langlands

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands.AG Space _root_.CategoryTheory GD MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}

lemma Setting.Balanced.slide_amount {ν : D.Trace} (n : D.Balanced ν)
    {U V : Set D.Stone} (c : IsClopen U) (j : R.JAll)
    (h : ∀ d, d ∈ V ↔ op j • d ∈ U) :
    ν.amount V = ν.amount U := by
  have e : V = (fun d => op j • d) ⁻¹' U := Set.ext h
  have b : IsClopen V := e ▸ c.preimage (continuous_const_smul _)
  rw [ν.amount_eq b, ν.amount_eq c]
  apply n.invariant _ _ j
  intro d
  classical
  change (if d ∈ V then (1:ℝ) else 0) = if op j • d ∈ U then (1:ℝ) else 0
  simp only [h]

def Layer.vantage (O : Layer S) : O.reed.Map (Reed.raw S O.level) :=
  ⟨O.spBase, O.equivariant_spBase, fun _ => (S.forget_refl _).symm⟩


variable [ChowBM R.k] [Biv (Space R.k)] {P : Payload R.k} {O : Layer S}

namespace Fuselage
section
variable {l : ℕ} (B : Fuselage S l P)
  (Z : Lug S l)
  (f : O.Map (.plain S l)) (h : l ≤ O.level)
  {a : B.plane Z ⟶ (Layer.plain S l).sp}
  (ea : a ≫ (Layer.plain S l).spBase = B.vector Z)

include ea in
lemma tarmac :
    IsPullback (B.tail Z (r := O.reed) h) (B.down Z h) f.sp a := by
  apply (B.down_square Z (r := O.reed) h).of_iso (.refl _) (.refl _) (.refl _)
    (asIso (Layer.plain S l).spBase).symm
  · simp
  · simp
  · simp only [Iso.refl_hom, Category.id_comp,Iso.symm_hom]
    exact (Iso.comp_inv_eq _).mpr f.spBase_comm
  · simp only [Iso.refl_hom, Category.id_comp,Iso.symm_hom]
    exact (Iso.comp_inv_eq _).mpr ea.symm
end
end Fuselage

section
variable [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [Cup.API R.k] [ECyAPI R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
  [S.WeightLaw] [S.ChangeLaw] [S.RateAPI]

lemma Reading.quote {Q : Layer S}
    [NeZero O.level] [NeZero Q.level]
    {f : O.Map Q} (hf : f.Rises) (r : Reading D O) (ho : O.Valid)
    {ν} (w : D.Balanced ν)
    {X Y Z : Space R.k} {G : GD X} {H : GD Y} {I : GD Z}
    {x : X ⟶ S.atlas Q.level} {a : X ⟶ Q.sp} (ea : a ≫ Q.spBase = x)
    {z : Z ⟶ O.sp} {d : Z ⟶ X}
    (s : IsPullback z d f.sp a)
    {y : Y ⟶ S.atlas O.level} {u : Y ⟶ X} {i : Z ⟶ Y}
    (t : IsPullback y u (S.forget f.le) x)
    (g : IsPullback z i O.spBase y)
    (e : i ≫ u = d)
    (B : H.Map G u)
    (F : I.Map H i)
    (hy : Cup.Stage (S.gd O.level) H y)
    (hz : Cup.Stage O.spAct.gd I z)
    {ls : List G.lineR} {m n : ℤ}
    (tk : Cup.Ticket (S.gd Q.level) (S.overhead Q.level) n G x ls)
    (hn : n - m = S.overhead Q.level - S.overhead O.level)
    {v : Set Z.Pt} (c : IsClopen v) (j : I.Stable v)
    {b : ℝ}
    (hw : ∀ (p : Badge S R.home) x, p.low O.level = y.app x →
      ν.amount {d | ∃ a, bpt ((ptIso _).hom ≫ ofPoint a) ∈ v ∧
        i.app a = x ∧ z.app a = r.lands p d} = b)
    (θ : ECy X n) :
    (r.rate ν).cup.app I z ((ls.map (linePull B)).map (linePull F))
        (ECy.clip v ((f.spTether (S.forgetOp f.le)).app s m θ)) =
      b * (S.rawDegree Q.level).cup.app G x ls θ := by
  subst x
  have sh := Shape.ChangeLaw.shift (S := S) f.le
  have hty : Cup.Ticket (S.gd O.level) (S.overhead O.level) m H y
      (ls.map (linePull B)) := by
    refine ⟨hy,sh.dim t tk.charted tk.dim hn,?_,?_⟩
    · rw [List.length_map]
      linarith [tk.len]
    rintro k hk
    obtain ⟨k,uk,rfl⟩ := List.mem_map.mp hk
    exact Cup.port_pull (tk.port k uk) B
  rw [(hf.via s tk.charted t i g.w.symm e).2 (Shape.RateAPI.rises f.le).degree
    tk.dim hn]
  refine (Shape.RateAPI.cup_label r ho w hy hz i g F c j hw hty _).trans ?_
  have h := sh.cup (S.weight Q.level).valid (S.weight O.level).valid
    t tk hy B hn θ
  rw [one_mul] at h
  exact congrArg (b * ·) h

end

namespace Shape.Center.Latch

variable {c : S.Center} {T : Trait S} {n : ℕ+} {L : c.Latch T n}
  (B : Fuselage S L.level P) {r : Reading D O}
  {h : L.level ≤ O.level}
  {U : Set D.Stone} {v : Set (L.cloak.Q.twist O.reed h).space.Pt}

lemma Selects.mask_weight (s : L.Selects r h U v) (cU : IsClopen U)
    {ν} (w : D.Balanced ν)
    (b : Badge S R.home) x
    (hx : b.low O.level = (B.tail L.cloak.Q (r := Reed.raw S O.level) h).app x) :
    ν.amount {d | ∃ a, bpt ((ptIso _).hom ≫ ofPoint a) ∈ (ptMap prod.fst ⁻¹' v) ∧
      (B.turn L.cloak.Q h h O.vantage).app a = x ∧
      (B.tail L.cloak.Q h).app a = r.lands b d} = ν.amount U := by
  have sq : IsPullback _ _ (S.forget (show (L.level:ℕ∞) ≤ O.level by exact_mod_cast h))
      (B.vector L.cloak.Q) := B.down_square _ (r := Reed.raw S O.level) h
  obtain ⟨j,bj⟩ := L.badge b (by
    have u := sq.w_app x
    erw [← hx,b.forget_low] at u
    exact ⟨_,u.symm⟩)
  apply w.slide_amount cU j⁻¹
  intro d
  simp only [Set.mem_ofPred_eq]
  have eq : r.lands b d = r.pick (j • b).inspector (op j⁻¹ • d) := by
    rw [Badge.smul_inspector,r.shift,MulOpposite.op_inv,smul_inv_smul]
    rfl
  have check (a) (e : (B.tail L.cloak.Q (r := O.reed) h).app a = r.lands b d) :
      bpt ((ptIso _).hom ≫ ofPoint a) ∈ ptMap prod.fst ⁻¹' v ↔ op j⁻¹ • d ∈ U := by
    change ptMap prod.fst (bpt (spot a)) ∈ v ↔ _
    rw [spot_bpt, ptMap_ratPt]
    exact s.test _ _ _ bj (e.trans eq)
  constructor
  · rintro ⟨a,m,-,e⟩
    exact (check a e).mp m
  · intro yes
    obtain ⟨a,u,t⟩ := (B.turn_square L.cloak.Q h h O.vantage).exists_app (r.lands b d) x
      ((r.base _ _).trans hx)
    exact ⟨a,(check a u).mpr yes,t,u⟩

variable [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [Cup.API R.k] [ECyAPI R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
  [S.WeightLaw] [S.ChangeLaw] [S.RateAPI]
  [Brooke.Bay R] [LandAPI S]

lemma Selects.mask_height [NeZero (Layer.plain S L.level).level] [NeZero O.level]
    (s : L.Selects r h U v) (cU : IsClopen U)
    (p : P.Valid)
    (ho : O.Valid)
    {ν} (w : D.Balanced ν)
    {f : O.Map (.plain S L.level)} (hf : f.Rises)
    {a : B.plane L.cloak.Q ⟶ (Layer.plain S L.level).sp}
    (ea : a ≫ (Layer.plain S L.level).spBase = B.vector L.cloak.Q)
    {ls} {n m : ℤ}
    (tk : Cup.Ticket (S.gd L.level) (S.overhead L.level) n
      (B.planeG L.cloak.Q) (B.vector L.cloak.Q) ls)
    (hn : n - m = S.overhead L.level - S.overhead O.level)
    (θ : ECy _ n) :
    (r.rate ν).cup.app (B.jetG L.cloak.Q (r := O.reed) h) (B.tail L.cloak.Q h)
        (ls.map (linePull (B.downMap L.cloak.Q h)))
        (ECy.clip (ptMap prod.fst ⁻¹' v)
          ((f.spTether (S.forgetOp f.le)).app (B.tarmac _ f h ea) m θ)) =
      ν.amount U *
        (S.rawDegree L.level).cup.app (B.planeG L.cloak.Q) (B.vector L.cloak.Q) ls θ := by
  have : NeZero L.level := ⟨Nat.ne_zero_of_lt L.pos⟩
  let k := O.vantage
  have list : (ls.map (linePull (B.downMap L.cloak.Q h))).map
      (linePull (B.turnMap L.cloak.Q h h k)) = ls.map (linePull (B.downMap L.cloak.Q h)) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => B.turn_pull ..
  rw [← list]
  have z := L.cloak.surface
  exact r.quote hf ho w ea (B.tarmac _ f h ea) (B.down_square _ (r := Reed.raw S O.level) h)
    (B.turn_square _ h h k) (B.turn_down _ h h k)
    (B.downMap _ h) (B.turnMap _ h h k)
    (B.jet_stage (r := Reed.raw S O.level) h p z (Brooke.Bay.raw S O.level).charted)
    (B.jet_stage (r := O.reed) h p z ho.habit.chart_sp)
    tk hn (s.clopen.preimage (continuous_ptMap _))
    (s.stable.preimage ((B.jetAct L.cloak.Q (r := O.reed) h).map))
    (s.mask_weight B cU w) θ

end Shape.Center.Latch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! ## Stripe: Sliding a stripe through two towers

An exceptional stripe in a top cycle travels unchanged (except the
tether itself) through both the payload cap and the layer ascent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.ECy
open Space _root_.CategoryTheory Cup

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
  [ECyAPI k] [ChartDimAPI k]
  {X Y X' Y' : Space k}
  {n m d : ℤ}

structure Stripe (i : Y ⟶ X) (z : ECy X n) (w : ECy Y n) : Prop where
  xs : Charted X
  ys : Charted Y
  dim : DimLE X n
  closed : ClosedImm i
  clip_eq : clip (Set.range (ptMap i)) z = push i w

namespace Stripe
variable {i : Y ⟶ X} {z : ECy X n} {w : ECy Y n} (e : Stripe i z w)

include e
omit [Biv (Space k)] [ECyAPI k] in
lemma proper : PQPProper i :=
  .of_closedImm e.ys e.xs e.closed

omit [Biv (Space k)] [ECyAPI k] in
lemma ydim : DimLE Y n :=
  e.ys.dimLE_immersion e.xs (ChartDimAPI.closed_immersion e.closed) e.dim

lemma tower
    {G H : Space k} {p : H ⟶ G} {α : Tether p}
    (ha : α.Valid d) (r : Tether.Room p d) (h : n - m = d)
    {a : X ⟶ G} {b : X' ⟶ H} {u : X' ⟶ X}
    {a' : Y ⟶ G} {b' : Y' ⟶ H} {v : Y' ⟶ Y}
    {j : Y' ⟶ X'}
    (s : IsPullback b u p a)
    (t : IsPullback b' v p a')
    (q : IsPullback j v u i)
    (e1 : i ≫ a = a')
    (e2 : j ≫ b = b') :
    Stripe j (α.app s m z) (α.app t m w) := by
  subst a'
  subst b'
  have x' := (r.base s).source e.xs
  have y' := (r.base t).source e.ys
  have dx := (r.base s).source_dim e.xs e.dim h
  have dy := (r.base t).source_dim e.ys e.ydim h
  refine ⟨x',y',dx, ChartedAPI.closed_base e.closed q.flip, ?_⟩
  rw [q.range_ptMap, ha.clip_app r s e.xs e.dim h, e.clip_eq]
  exact (ha.rule s q e.xs x' e.ys y').push e.dim dx e.ydim dy h e.proper w

lemma inset (v : Set Y.Pt) :
    clip (ptMap i '' v) z = push i (clip v w) := by
  have mono : Function.Injective (ptMap i) :=
    ChartDimAPI.injective_pt (ChartDimAPI.closed_immersion e.closed)
  have r : clip (ptMap i '' v) z =
      clip (ptMap i '' v) (clip (Set.range (ptMap i)) z) := by
    apply ext_coeff e.xs e.dim
    intro x d
    simp only [coeff_clip e.xs e.dim _ _ x d]
    split
    · rename_i s; exact (ite_eq_left (Set.image_subset_range _ _ s)).symm
    · rfl
  rw [r,e.clip_eq,clip_push e.xs e.ys e.proper e.dim e.ydim,Set.preimage_image_eq _ mono]

end Stripe
end OAI.NumberTheory.Langlands.AG.ECy

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuselage

open Langlands.AG Space _root_.CategoryTheory GD

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {l : ℕ} {P : Payload R.k}
  (B : Fuselage S l P)
  (Z : Lug S l)
  {O : Layer S}

abbrev altitude (_B : Fuselage S l P) : ℤ :=
  S.overhead l + S.dim

abbrev loadDim (_B : Fuselage S l P) : ℕ :=
  S.dim + P.dim

abbrev trimDim : ℤ :=
  S.overhead l + (B.loadDim : ℤ)

omit [Orientation R.k] [ChartChow R.k] [Good (pt R.k)] in
lemma trimDiff : B.altitude - B.trimDim = -(P.dim : ℤ) := by
  simp [altitude,trimDim,loadDim]

omit [Orientation R.k] [ChartChow R.k] [Good (pt R.k)] in
lemma jetDiff (O : Layer S) :
    B.trimDim - O.fdim B.loadDim = S.overhead l - S.overhead O.level :=
  add_sub_add_right_eq_sub ..

abbrev planeCap (z : ECy Z.space B.altitude) : ECy (B.plane Z) B.trimDim :=
  ECy.cap (P.op.base (prod.isPullback Z.space P.space).flip) B.trimDim z

section
variable (f : O.Map (.plain S l)) {a : B.plane Z ⟶ (Layer.plain S l).sp}

abbrev jetCap (β : Op (S.forget f.le))
    (h : l ≤ O.level) (ea : a ≫ (Layer.plain S l).spBase = B.vector Z)
    (z : ECy Z.space B.altitude) :
    ECy (B.jet Z (r := O.reed) h) (O.fdim B.loadDim) :=
  (f.spTether β).app (B.tarmac Z f h ea) (O.fdim B.loadDim) (B.planeCap Z z)
end

variable [ECyAPI R.k] [ChartDimAPI R.k] [SlipstreamAPI R]
  {Z} {W : Lug S l} {z : ECy Z.space B.altitude} {w : ECy W.space B.altitude}

lemma plane_stripe
    (p : P.Valid) (g : Lug.Hom W Z) (s : ECy.Stripe g.f z w) :
    ECy.Stripe (B.fork g) (B.planeCap Z z) (B.planeCap W w) :=
  s.tower (Cup.Tether.valid_op p.proper.rep p.degree)
    (SlipstreamAPI.room p) B.trimDiff (prod.isPullback _ _).flip (prod.isPullback _ _).flip
    (B.fork_square g).flip rfl rfl

lemma jet_stripe
    (p : P.Valid) (g : Lug.Hom W Z) (s : ECy.Stripe g.f z w)
    {f : O.Map (.plain S l)} (hf : f.Rises)
    {β : Op (S.forget f.le)} (hb : S.RiseOp f.le β) (h : l ≤ O.level)
    {a : B.plane Z ⟶ (Layer.plain S l).sp}
    {b : B.plane W ⟶ (Layer.plain S l).sp}
    (ea : a ≫ (Layer.plain S l).spBase = B.vector Z)
    (eb : b ≫ (Layer.plain S l).spBase = B.vector W) :
    ECy.Stripe (B.jetFork h g)
      (B.jetCap Z f β h ea z)
      (B.jetCap W f β h eb w) := by
  apply (B.plane_stripe p g s).tower (hf.valid hb.degree) hf.room _
    _ _ (B.fork_down h g) _ (B.jetFork_over h g)
  · exact B.jetDiff O
  · rw [← cancel_mono (Layer.plain S l).spBase, Category.assoc,ea,eb]
    exact B.fork_over g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuselage

end

/-! ## Valve: Charging a masked stripe on the product plane -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands.AG Space GD _root_.CategoryTheory

lemma AG.Cup.Cart.cancel_arr {k : Type} [Field k]
    {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
    {x : X ⟶ Y} {y : Y ⟶ Z} {z : X ⟶ Z}
    {F : G.Map H x} {B : H.Map I y} {C : G.Map I z}
    (b : Cart B) (c : Cart C) (e : F.arr ≫ B.arr = C.arr) :
    Cart F := by
  apply Cart.of_trans _ b
  have eq := (F.trans B).obj_eq_of_arr C e
  subst z
  unfold Cart
  rw [show (F.trans B).arr = _ from e]
  exact c

namespace LatticeModifications.Wall

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]
  {S : Shape R} {l : ℕ} {P : Payload R.k}

namespace Fuselage
variable (B : Fuselage S l P)
  {Z W : Lug S l} {r : Reed S}

lemma jetForkCart (h : l ≤ r.level) (g : Lug.Hom W Z) :
    Cup.Cart (B.jetForkMap h g) :=
  (Cup.Cart.action (B.jetAct Z h)).cancel_arr
    ((Cup.Cart.action (B.jetAct W h)).trans
      (show Cup.Cart (g.twist_equivariant r h).map from
        (g.twist_equivariant r h).cart_of_level rfl)) rfl

variable [Orientation R.k] [ChartChow R.k]

open ECy

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
lemma stripe_charge [ChartDimAPI R.k] [ECyAPI R.k] [Cup.API R.k]
    (g : Lug.Hom W Z) (h : l ≤ r.level)
    {z : ECy (B.jet Z h) n} {w : ECy (B.jet W h) n}
    (s : Stripe (B.jetFork h g) z w)
    (stage : Cup.Stage r.act.gd (B.jetG Z h) (B.tail Z h))
    {μ : Cup.Degree r.act.gd d} (val : μ.Valid)
    {ls : List (B.planeG Z).lineR} (port : ∀ x ∈ ls, x ∈ Cup.port (B.planeG Z))
    (v : Set (W.twist r h).space.Pt) :
    μ.cup.app (B.jetG Z h) (B.tail Z h) (ls.map (linePull (B.downMap Z h)))
        (clip (ptMap prod.fst ⁻¹' (ptMap (g.twist r h) '' v)) z) =
      μ.cup.app (B.jetG W h) (B.tail W h)
        ((ls.map (linePull (B.forkMap g))).map (linePull (B.downMap W h)))
        (clip (ptMap prod.fst ⁻¹' v) w) := by
  rw [← (B.jetFork_square h g).flip.pt_image_preimage, s.inset,
    val.laws.push stage s.dim s.ys s.ydim s.proper _ (B.jetForkCart h g),
    B.jetFork_over]
  · rw [List.map_map,List.map_map]
    have e := funext (B.fork_pull h g)
    simp_rw [Function.comp_def, e]
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact Cup.port_pull (port _ ht) _

end Fuselage

namespace Shape.Center.Latch
open ECy

variable [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {D : Setting R} {O : Layer S}
  {c : S.Center} {T : Trait S} {n : ℕ+} {L : c.Latch T n}
  (B : Fuselage S L.level P)
  {h : L.level ≤ O.level} {r : Reading D O}
  {U : Set D.Stone} {v : Set (L.cloak.Q.twist O.reed h).space.Pt}
-- Rate charge on a list of lines ls of length loadDim, before /d!
abbrev earning (y : ECy L.cloak.Q.space B.altitude)
    (ls : List (B.planeG L.M.lug).lineR) : ℝ :=
  (S.rawDegree L.level).cup.app (B.planeG L.cloak.Q) (B.vector L.cloak.Q)
    (ls.map (linePull (B.forkMap L.cloak.qHom)))
    (B.planeCap L.cloak.Q y)

variable
  [ChartDimAPI R.k] [Cup.API R.k] [ECyAPI R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
  [Brooke.Bay R] [LandAPI S]
  [SlipstreamAPI R] [RiseAPI R]
  [S.WeightLaw] [S.ChangeLaw] [S.RateAPI]

lemma Selects.mask_revenue [NeZero (Layer.plain S L.level).level] [NeZero O.level]
    (s : L.Selects r h U v) (cU : IsClopen U)
    (p : P.Valid)
    (ho : O.Valid)
    {ν} (w : D.Balanced ν)
    (f : O.Map (.plain S L.level))
    {a : B.plane L.M.lug ⟶ (Layer.plain S L.level).sp}
    (ea : a ≫ (Layer.plain S L.level).spBase = B.vector L.M.lug)
    {ls : List (B.planeG L.M.lug).lineR} (hl : ls.length = B.loadDim)
    (port : ∀ x ∈ ls, x ∈ Cup.port (B.planeG L.M.lug))
    {z y} (e : Stripe (n := B.altitude) L.cloak.q z y) :
    (r.rate ν).cup.app (B.jetG L.M.lug (r := O.reed) h) (B.tail L.M.lug h)
        (ls.map (linePull (B.downMap L.M.lug h)))
        (clip (ptMap prod.fst ⁻¹' L.cloak.zone v)
          (B.jetCap L.M.lug f (S.forgetOp f.le) h ea z)) =
      ν.amount U * earning B y ls := by
  have : NeZero L.level := ⟨Nat.ne_zero_of_lt L.pos⟩
  have hf := f.rises L.pol.layer ho L.pos
  let g := L.cloak.qHom
  have eb : (B.fork g ≫ a) ≫ (Layer.plain S L.level).spBase = B.vector L.cloak.Q := by
    rw [Category.assoc,ea]
    exact B.fork_over g
  refine (B.stripe_charge g h (B.jet_stripe p g e hf (RateAPI.rises f.le) h ea eb)
    (B.jet_stage (r := O.reed) h p (Model.surface L.pol.toValid) ho.habit.chart_sp)
    (RateAPI.rated r ho w).valid port v).trans ?_
  apply s.mask_height B cU p ho w hf eb _ (B.jetDiff O)
  refine ⟨B.plane_stage p L.cloak.surface,(B.plane_stripe p g e).ydim,
    by simp [hl, Fuselage.trimDim],?_⟩
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact Cup.port_pull (port _ ht) _

end Shape.Center.Latch
end LatticeModifications.Wall
end OAI.NumberTheory.Langlands

end
