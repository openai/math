module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Frame
public import OAI.NumberTheory.Langlands.AG.Accept.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.DzeroProof
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.AG.BevAPI.BevAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Display
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Stable
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Roster
import OAI.NumberTheory.Langlands.LatticeModifications.Shine

/-!
# From frame and marker Chow equations to desk relations
-/

@[expose] public section

noncomputable section

/-!
## Tender relations from frame sighting
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space GD Tangent

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

namespace Counter.Battalion

variable {B : Battalion S σ} {i j : B.I} [B.Rich]

omit [Finite σ] in
private def tile (d : (B.q i).E) : (B.q i).Pixel :=
  let e := (B.q i).costs.eff d
  let g := (B.healthy i).good
  ⟨(B.q i).extent d,
    (e.closed g.toRegular).preimage (continuous_ptMap _),
    (e.stable g).preimage (B.q i).M.gdSp⟩

variable [ChartedAPI R.k] [FloorAPI R.k] [StampAPI]

lemma seal_fades {D : Space R.k} {β : Type} {L : β → QC.Line D}
    {d : (B.q i).E} (v : β → ((B.q i).ι → ℝ))
    (sights : (B.q i).M.Sights ((B.q i).costs.eCost d) L (fun j => (B.q i).H (v j)))
    {p} (r : Accept.Relation L p) :
    Fades i ((B.q i).extent d)
      (MvPolynomial.aeval (fun j => (B.q i).desk.deriv (v j)) p) := by
  let s := tile d
  change Fades i s.set _
  change ∃ f, ∃ g : GD.Map s.gd (GD.discrete D) f, ∀ j,
    wt ((L j).quiet.pull g) = (B.q i).value s (v j) at sights
  obtain ⟨f,g,h⟩ := sights

  have m : Accept.gauge L ≤ (measured i s).comap (EPicR.pull g) := by
    rw [Accept.gauge, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    change EPicR.pull g (EPicR.cls _) ∈ measured i s
    rw [EPicR.pull_cls]
    exact ⟨v j, (h j).symm⟩
  let q : Tangent.Test (Accept.gauge L) (measured i s) := ⟨f,g,m⟩
  apply run_zero.mp
  rw [Accept.handoff (run i s.set) p (fun j => run_deriv (v j))]
  rw [← quote_zero r q]
  refine (Accept.handoff ((quoteRun i s).comp q.pull) p ?_).symm
  intro j
  rw [AlgHom.comp_apply, Tangent.Test.pull_charLine, charLine, quoteRun_ι]
  change price i s (wt ((L j).quiet.pull g)) = _
  rw [h, price_value]

end Counter.Battalion

namespace Counter

def ink (Q : Counter S σ) (u : S.Panel → σ → ℝ) :
    MvPolynomial S.Panel ℚ →ₐ[ℚ] Q.desk.Poly :=
  MvPolynomial.aeval (fun t => Q.desk.deriv (Q.hor (u t)))

structure Tender (Q : Counter S σ)
    (u : S.Panel → σ → ℝ) (p : MvPolynomial S.Panel ℚ)
    (b : Regalia S.Panel) (v w : Q.E) : Prop where
  face : Q.desk.ZeroOn [v] (Q.ink u p)
  back : Q.desk.ZeroOn [w] (Q.npoly b u v)

namespace Battalion

variable {B : Battalion S σ} {i j : B.I} [B.Rich]

lemma Move.canvas (f : B.Move i j) (x) :
    f.vec ((B.q i).hor x) = (B.q j).hor x :=
  f.good.hom_horizontal (B.healthy j) rfl x

lemma Move.ink (f : B.Move i j) (u) (p) :
    f.poly ((B.q i).ink u p) = (B.q j).ink u p :=
  Accept.handoff f.poly p fun _ =>
    (f.hom.poly_deriv _).trans (congrArg _ (f.canvas _))

variable [ChartedAPI R.k] [FloorAPI R.k] [StampAPI]

lemma tender {D E : Space R.k} {L : S.Panel → QC.Line D}
    {N : Option S.Panel → QC.Line E}
    {u : S.Panel → σ → ℝ}
    (width : ∀ t, (B.q i).L (u t) = (B.q i).M.panelPay t)
    {v w : (B.q i).E}
    (sv : (B.q i).M.Sights ((B.q i).costs.eCost v) L (B.q i).M.panelPay)
    (sw : (B.q i).M.Sights ((B.q i).costs.eCost w) N
      (fun | some t => (B.q i).M.panelPay t | none => (B.q i).M.cl ((B.q i).costs.eCost v)))
    {p : MvPolynomial S.Panel ℚ} {b : Regalia S.Panel}
    (rp : Accept.Relation L p)
    (rb : Accept.Relation N b.poly) :
    Later i (fun j f => (B.q j).Tender u p b (f.depth v) (f.depth w)) := by
  have face : Later i (fun j f =>
      (B.q j).desk.ZeroOn [f.depth v] (f.poly ((B.q i).ink u p))) := by
    apply Fades.single _ Set.Subset.rfl
    exact seal_fades (fun t => (B.q i).hor (u t)) (by simpa only [H_hor,width]) rp
  have back : Later i (fun j f =>
      (B.q j).desk.ZeroOn [f.depth w] (f.poly ((B.q i).npoly b u v))) := by
    apply Fades.single _ Set.Subset.rfl
    let pay : Option S.Panel → (B.q i).ι → ℝ
      | some t => (B.q i).hor (u t)
      | none => (B.q i).desk.v v
    have sw' : (B.q i).M.Sights ((B.q i).costs.eCost w) N (fun t => (B.q i).H (pay t)) := by
      convert sw using 1
      funext t
      cases t <;> simp only [pay, H_v, H_hor, width]
    convert seal_fades pay sw' rb using 1
    unfold npoly Regalia.normal
    congr 2
    funext t
    cases t <;> rfl
  refine (face.and back).mono ?_
  rintro j f ⟨hf,hb⟩
  constructor
  · rw [← f.ink]
    exact hf
  · rw [← poly_npoly f.canvas v]
    exact hb

end Counter.Battalion

namespace Brocade

variable [ChartedAPI R.k] [FloorAPI R.k] [StampAPI]

open Filter Counter.Battalion

variable {A : Ordnance S} {d : Dial S σ} {marked bare : Brocade S}

lemma Renders.tender
    {D E : Space R.k} {L : S.Panel → QC.Line D} {N : Option S.Panel → QC.Line E}
    {n} {c : marked.Seal A.D} {c₀ : bare.Seal A.D}
    (fr : marked.Renders bare A c c₀ n L N)
    (tm : marked.Trade A c n) (tb : bare.Trade A c₀ n)
    (ba : A.Body) (hd : d.Valid)
    {u : S.Panel → σ → ℝ} (hu : d.Lifts u)
    {p : MvPolynomial S.Panel ℚ} {b : Regalia S.Panel}
    (rp : Accept.Relation L p)
    (rb : Accept.Relation N b.poly)
    {U} (hU : A.D.Coin U) :
    ∀ᶠ X : A.Rig in atTop,
      let Q := (A.alcove d).q X
      ∃ v w : Q.E,
        marked.Prices c n U X (Q.costs.eCost v) ∧
        bare.Prices c₀ n U X (Q.costs.eCost (v+w)) ∧
        Q.Tender u p b v w := by
  obtain ⟨i,v₀,w₀,pv,pw,ew,sv,sw⟩ := fr U hU
  let B := A.roster d
  have : B.Rich := A.roster_rich ba hd
  obtain ⟨v,rfl⟩ := (B.healthy i).full.range_eCost (tm.eff pv)
  obtain ⟨w,rfl⟩ := (B.healthy i).full.range_eCost ew
  have wi (t) : (B.q i).L (u t) = _ := congrArg i.farm.hrz (hu t)
  obtain ⟨j,g,h⟩ :=
    Counter.Battalion.tender (B:=B) (i:=i) (v:=v) (w:=w) wi sv sw rp rb (Move.id (B:=B) i)
  change A.Rig at j
  filter_upwards [eventually_ge_atTop (j : A.Rig)] with X hX
  obtain ⟨a⟩ := hX
  let f : B.Move i X := (a.parade d).comp (g.comp (Move.id (B:=B) i))
  refine ⟨f.depth v, f.depth w, ?_, ?_, h (a.parade d)⟩
  · change marked.Prices c n U X ((B.q X).costs.eCost _)
    obtain ⟨a',ha⟩ := Ordnance.on_parade f
    rw [Move.eCost_depth, ← ha]
    exact tm.up a' pv
  · change bare.Prices c₀ n U X ((B.q X).costs.eCost (f.depth v + f.depth w))
    obtain ⟨a',ha⟩ := Ordnance.on_parade f
    rw [← map_add, Move.eCost_depth, map_add, ← ha]
    exact tb.up a' pw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade

/-!
## Earning Chow equations
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Earn

open AG Space _root_.CategoryTheory
variable {β : Type} {k : Type} [Field k] {Z C : Space k} {L : β → QC.Line Z}

def Lit (L : β → QC.Line Z) : Prop :=
  ∃ E : QC.Line Z, Ample E ∧
    ∀ T : AddSubgroup (Pic Z), (∀ j, (L j).cls ∈ T) → E.cls ∈ T

lemma lit_of_sum {ι : Type} [Fintype ι] {H : ι → QC.Line Z}
    (h : ∃ E : QC.Line Z, Ample E ∧
        ∃ w : ι → ℤ, E.cls = ∑ i, w i • (H i).cls)
    (idx : ι ≃ β) :
    Lit (fun j => H (idx.symm j)) := by
  obtain ⟨E,a,w,e⟩ := h
  refine ⟨E,a,fun T m => ?_⟩
  rw [e]
  refine T.sum_mem ?_
  intro i _
  apply zsmul_mem
  simpa using m (idx i)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

private lemma negative (E : QC.Line Z) : c1 E.dual = - c1 E := by
  have u : c1 (E.dual.mul E) = c1 (.one Z) := c1_iso E.evalIso
  have t : c1 ((QC.Line.one Z).mul E) = c1 E := c1_iso (QC.tensorLid _)
  rw [c1_mul] at u t
  apply eq_neg_of_add_eq_zero_left
  rw [u]
  exact add_right_cancel (t.trans (zero_add _).symm)


variable [AmpleAPI] [Accept.API k]

lemma Lit.accept [Good C] [QP C] (h : Lit L)
    {i : C ⟶ Z} (cl : ClosedImm i) (sm : Smooth (toPt C))
    {p : MvPolynomial β ℚ}
    (e : MvPolynomial.aeval (fun j => A.pull i (c1 (L j))) p = 0) :
    Accept.Relation (fun j => (L j).pull i) p := by
  apply Accept.API.accept sm
  · obtain ⟨E,a,m⟩ := h
    refine Accept.Spacious.of_cls (a.pull cl.affine.quasiAffine) ?_
    intro T hm
    rw [← Pic.pull_cls]
    exact m (T.comap (Pic.pull i)) hm
  · simpa only [c1_pull]

lemma Lit.normal [Grass.API] (h : Lit L)
    {I : QC Z} (fi : I.IsFinite) [QP (ProjB I)] [Good (ProjB I)]
    (sm : Smooth (toPt (ProjB I)))
    {Q : Option β → QC.Line (ProjB I)}
    (qs : ∀ j, Q (some j) = (L j).pull (Grass.π I 1)) (qn : Q none = (ProjB.O1 I).dual)
    {p : Regalia β}
    (e : p.normal (fun j => A.pull (Grass.π I 1) (c1 (L j))) (-hyperplane I) = 0) :
    Accept.Relation Q p.poly := by
  let π := Grass.π I 1
  apply Accept.API.accept sm
  · obtain ⟨E,a,m⟩ := h
    obtain ⟨d,ad⟩ := ((ProjB.relAmple_O1 fi).eventually_ample a).exists
    refine Accept.Spacious.of_cls ad ?_
    intro T g
    rw [QC.Line.cls_mul, QC.Line.cls_pow]
    apply T.add_mem
    · simpa [qn] using g none
    · rw [← Pic.pull_cls]
      apply zsmul_mem
      exact m (T.comap (Pic.pull π)) (fun j => by
        change Pic.pull _ _ ∈ T
        rw [Pic.pull_cls, ← qs]
        exact g _)
  · unfold Regalia.normal at e
    convert e using 1
    congr 2
    funext j
    cases j with
    | some j => rw [qs, c1_pull]
    | none => rw [qn, negative]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Earn

namespace OAI.NumberTheory.Langlands.LatticeModifications.Earn

variable {β : Type} {A : Type*} [CommRing A] [Algebra ℚ A]
open MvPolynomial

def stroke (l : List β) : MvPolynomial β ℚ := (l.map X).prod

lemma eval_stroke (u : β → A) (l : List β) :
    aeval u (stroke l) = (l.map u).prod := by
  induction l with
  | nil => simp [stroke]
  | cons a l ih => simpa [stroke] using congrArg (u a * ·) ih

def contrast (a : ℚ) (p : Regalia β) (b : ℚ) (q : Regalia β) : MvPolynomial β ℚ :=
  a • p.normal X 0 - b • q.normal X 0

lemma eval_contrast (u : β → A) (a : ℚ) (p : Regalia β) (b : ℚ) (q : Regalia β) :
    aeval u (contrast a p b q) = a • p.normal u 0 - b • q.normal u 0 := by
  have ev (r : Regalia β) : aeval u (r.normal (X (R:=ℚ)) 0) = r.normal u 0 := by
    refine AG.Accept.handoff _ r.poly ?_
    rintro (_|j) <;> simp
  rw [contrast, map_sub, map_smul, map_smul, ev, ev]

end OAI.NumberTheory.Langlands.LatticeModifications.Earn

namespace OAI.NumberTheory.Langlands.LatticeModifications.Earn

open AG Space _root_.CategoryTheory Rialto

variable {e : ℕ} {E : Type} {P : Profile e E} {a : Mosaic P.word}

section
variable {β k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable (z : P.Marker a k) (idx : P.Panel ≃ β)

def front (j : β) : A z.C :=
  A.pull z.ι (c1 (P.castLine a k (idx.symm j)))

def back (I : QC (P.castSpace a k)) (j : β) : A (ProjB I) :=
  A.pull (Grass.π I 1) (c1 (P.castLine a k (idx.symm j)))

variable [ChernAPI k]

lemma dry [MassAPI k] (l : List β) (h : l.length = z.m + 1) :
    MvPolynomial.aeval (front z idx) (stroke l) = 0 := by
  have degree (ls : List β) :
      (ls.map (front z idx)).prod.HasDegree (ls.length : ℤ) := by
    induction ls with
    | nil => simpa using Op.HasDegree.one z.C
    | cons j ls ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact ((c1_degree _).pull z.ι).mul ih
  rw [eval_stroke]
  apply z.panorama.outside (degree l)
  simp [h]

variable [CourtAPI] [AmpleAPI] [Grass.API] [BevAPI k] [ChowModelAPI k] [Accept.API k]

lemma forms {I : QC (P.castSpace a k)} {i : I ⟶ QC.unit _} (c : Bev.Cuts z.ι i)
    {b} {p : MvPolynomial β ℚ}
    (eq : MvPolynomial.aeval (front z idx) p = 0)
    (bl : Regalia.normal b (back idx I) (-hyperplane I) = 0) :
    Accept.Relation (z.deskP idx) p ∧ Accept.Relation (P.deskQ idx I) b.poly := by
  have := z.court.qp
  have D := P.cast_court a k
  rw [z.castDim] at D
  have := D.qp
  obtain ⟨q,sm,_⟩ := BevAPI.geometry c z.court.smooth D.smooth
    z.court.fibers D.fibers z.gap_pos
  have t := lit_of_sum (P.cast_ample a k) idx
  exact ⟨t.accept z.closed z.court.smooth eq,
    t.normal (c.finite (QP.finiteType _).1) sm (fun _ => rfl) rfl bl⟩

end

open Filter Wall GD

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {σ : Type} [Finite σ]

/-- Symbolic holding: any polynomial vanishing on the center gives
a relation on the first price, with the complementary relation on
the buffer. -/
def Holding (z : P.Marker a R.k) (idx : P.Panel ≃ S.Panel) (b : Regalia S.Panel)
    (marked bare : Brocade S) (A : Ordnance S)
    (c : marked.Seal A.D) (c₀ : bare.Seal A.D) (n : ℕ+)
    (d : Dial S σ) (u : S.Panel → σ → ℝ) : Prop :=
  ∀ {p : MvPolynomial S.Panel ℚ}, MvPolynomial.aeval (front z idx) p = 0 →
    ∀ {U}, A.D.Coin U →
    ∀ᶠ X : A.Rig in atTop,
      let Q := (A.alcove d).q X
      ∃ v w : Q.E,
        marked.Prices c n U X (Q.costs.eCost v) ∧
        bare.Prices c₀ n U X (Q.costs.eCost (v+w)) ∧
        Q.Tender u p b v w

variable [ChernAPI R.k] {z : P.Marker a R.k} {idx : P.Panel ≃ S.Panel}
  {marked bare : Brocade S} {A : Ordnance S} {c : marked.Seal A.D} {c₀ : bare.Seal A.D}
  {n : ℕ+} {d : Dial S σ} {u : S.Panel → σ → ℝ} {b : Regalia S.Panel}

lemma Holding.thin [MassAPI R.k]
    (h : Holding z idx b marked bare A c c₀ n d u) :
    marked.Thin A d c n u z.m := by
  intro U hU l hl
  filter_upwards [h (dry z idx l hl) hU] with X hX
  obtain ⟨v,_,hv,_,t⟩ := hX
  refine ⟨v,hv,?_⟩
  simpa only [Wall.Counter.ink, eval_stroke] using t.face

lemma holding [CourtAPI] [AmpleAPI] [Grass.API]
    [BevAPI R.k] [ChowModelAPI R.k] [Accept.API R.k]
    [ChartedAPI R.k] [FloorAPI R.k] [StampAPI]
    {I : QC (P.castSpace a R.k)} {i : I ⟶ QC.unit _} (cu : Bev.Cuts z.ι i)
    (bl : Regalia.normal b (back idx I) (-hyperplane I) = 0)
    (fr : marked.Renders bare A c c₀ n (z.deskP idx) (P.deskQ idx I))
    (tm : marked.Trade A c n) (tb : bare.Trade A c₀ n)
    (ba : A.Body) (hd : d.Valid) (hu : d.Lifts u) :
    Holding z idx b marked bare A c c₀ n d u := by
  intro p e U hU
  obtain ⟨rp,rb⟩ := forms z idx cu e bl
  exact fr.tender tm tb ba hd hu rp rb hU

end OAI.NumberTheory.Langlands.LatticeModifications.Earn
