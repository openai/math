module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Exception
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
Supports and geometry of clipped tickets on a rig, financing criterion.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

/-!
Special supports, restriction from bare panel inputs. Weak funding
criterion by testing on residual support.
-/

section

open AG
variable {R : Roster} {S : Shape R} {Z : Space (WittVector R.p R.k)}
  {Seal : Setting R → Type} {j : S.Panel}

open Space _root_.CategoryTheory _root_.WittVector
variable {O : Layer S} {M : Farm O} {N : ℕ}

namespace Face

section
variable (M : Farm O) (p : VDivR M.param)

abbrev f : (Face M p).space ⟶ M.space := (Face M p).ι ≫ M.spIncl

abbrev grp : GD (Face M p).space := M.special.gd.red (M.supp p)

abbrev incl : (grp M p).Map M.special.gd (Face M p).ι :=
  M.special.gd.redMap _

abbrev edges : (grp M p).Map M.gd (f M p) :=
  (incl M p).trans M.gdSp

abbrev res : EPicR M.special.gd →ₗ[ℝ] EPicR (grp M p) :=
  EPicR.pull (incl M p)

end

variable {p q : VDivR M.param}

lemma chart [ChartedAPI R.k] (h : M.Day N) (hp : p.Eff) : Charted (Face M p).space :=
  h.chart.red (h.closed hp).isLocallyClosed

lemma surface (h : M.Day N) {u : EStamp M.gd} (v : u.Vertical M.param)
    (sub : M.supp p ⊆ M.supp v.imprint) :
    Surface M.param u (f M p) where
  zero _ _ := M.param_sp _
  van := by
    let d := u.ideal.defines_zeros
    obtain ⟨g,hg⟩ := d.closedImm.exists_lift (reduced_red _) (f M p) (by
      rintro _ ⟨x,rfl⟩
      have hx : ptMap (f M p) x ∈ u.supp := by
        rw [f, ptMap_comp, ← v.imprint_supp h.good.toRegular]
        exact sub ((range_red (M.supp p)).le ⟨_,rfl⟩)
      induction x using Pt.inductionField with | point K y =>
      rw [ptMap_point] at hx ⊢
      have he := (u.ideal.mem_vanishing _ _).mp (not_not.mp hx)
      obtain ⟨z,hz⟩ := (d.mem _).mpr (bot_unique he)
      exact ⟨_, (ptMap_point _ z ⊥).trans (by rw [hz])⟩)
    rw [← hg]
    exact fun _ x => (g.app x).property

/-- Inclusion of faces. -/
def nest (sub : M.supp p ⊆ M.supp q) : (Face M p).space ⟶ (Face M q).space :=
  (Face M q).lift (Face M p).ι
    (fun x => map_mem_red (𝟙 _) (fun z hz => by rw [ptMap_id]; exact sub hz) x.property)

def nestMap (sub : M.supp p ⊆ M.supp q) :
    (grp M p).Map (grp M q) (nest sub) :=
  (incl M p).lift (nest sub) rfl

lemma nest_res (sub : M.supp p ⊆ M.supp q) (x : EPicR M.special.gd) :
    EPicR.pull (nestMap sub) (res M q x) = res M p x := by
  rw [res,res,← EPicR.pull_comp,
    pull_eq_of_arr (a := (nestMap sub).trans (incl M q)) (b := incl M p) rfl rfl]

abbrev pay (M : Farm O) (p : VDivR M.param) (k : S.Panel) :=
  res M p (M.hrz (Regalia.kronecker k))

variable {u : EStamp M.gd} {T : Trait S} {w : Through T j M.param u Z}
  {L : Panels S Z}

/-- Geometry on a face. -/
structure Look (M : Farm O) {u : EStamp M.gd} (p : VDivR M.param)
    (w : Through T j M.param u Z) (L : Panels S Z) where
  surface : Surface M.param u (f M p)
  g : (Face M p).space ⟶ Z.baseChange constantCoeff
  ends : w.Ends (f M p) g
  map : (grp M p).Map (GD.discrete _) g
  gets : ∀ k, EPicR.pull map (L k) = pay M p k

lemma has_look [ChartedAPI R.k] [FpqcSheaf (Z.baseChange constantCoeff)]
    (h : M.Day N) (c : Charted M.space)
    (v : u.Vertical M.param) (hv : w.FaceValue v L) (hp : p.Eff)
    (sub : M.supp p ⊆ M.supp v.imprint) :
    Nonempty (Look M p w L) := by
  obtain ⟨g,hg,m,hm⟩ := hv
  have hg' : w.Shows (f M p) (nest sub ≫ g) := hg.pre (nest sub)
  have s := surface h v sub
  refine ⟨⟨s,_,hg'.ends s c (chart h hp), (nestMap sub).trans m, ?_⟩⟩
  intro k
  rw [EPicR.pull_comp,hm]
  exact nest_res sub _

/-- Detect weak-at on the face. -/
lemma weak_here (h : M.Day N) (hp : p.Eff) {x : EPicR M.special.gd}
    (hw : res M p x ∈ (grp M p).weak) (b : M.special.gd.Bill)
    (hb : b.pt ∈ M.supp p) : 0 ≤ b.eval x := by
  have sub := b.principal.range_subset b.map (h.closed hp) (h.stable hp) hb
  obtain ⟨g,e⟩ := b.reduced.exists_red_lift b.f sub
  let a : b.groupoid.Map (grp M p) g := b.map.lift g e
  let z : (grp M p).Bill := { b with f := g, map := a }
  have eq := pull_eq_of_arr (a := a.trans (incl M p)) (b := b.map) e rfl
  have := hw z
  change 0 ≤ b.charge (EPicR.pull a (EPicR.pull (incl M p) x)) at this
  rw [← EPicR.pull_comp, eq] at this
  exact this

lemma finance_edge (h : M.Day N) (he : (p-q).Eff) {κ : ℝ} (hk : 0 ≤ κ)
    {x : EPicR M.special.gd}
    (h₁ : x - κ • M.cl p ∈ M.special.gd.weak)
    (h₂ : res M (p-q) (x - κ • M.cl q) ∈ (grp M (p-q)).weak) :
    x - κ • M.cl q ∈ M.special.gd.weak := by
  intro b
  by_cases hb : b.pt ∈ M.supp (p-q)
  · exact weak_here h he h₂ b hb
  have w := h.weakAt he hb b rfl
  rw [map_sub,map_sub,sub_nonneg] at w
  refine (h₁ b).trans ?_
  rw [map_sub,map_sub,map_smul,map_smul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left w hk) _

end Face

/-- Shrink an aperture of finance. -/
lemma finance_mono {k : Type} [CommRing k] {W : Space k} {G : GD W} {x y : EPicR G}
    {κ c : ℝ} (hk : 0 ≤ κ) (le : κ ≤ c) (h₀ : x ∈ G.weak) (h₁ : x - c • y ∈ G.weak) :
    x - κ • y ∈ G.weak := by
  intro b
  rw [map_sub,map_smul,sub_nonneg]
  rcases le_total 0 (b.eval y) with hy|hy
  · have := h₁ b
    rw [map_sub,map_smul,sub_nonneg] at this
    exact (mul_le_mul_of_nonneg_right le hy).trans this
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hy).trans (h₀ b)

section
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma class_dual (l : ELine G) : EPicR.cls l.dual = -EPicR.cls l := by
  unfold EPicR.cls
  rw [l.cls_dual,map_neg]

def weight {ι : Type} [Fintype ι] (r : ι → ℝ) (P : ι → EPicR G) : EPicR G :=
  ∑ k, r k • P k

end

namespace Face

lemma cl_line (p : VDivR M.param) {d : EStamp M.gd} (v : d.Vertical M.param) :
    res M p (M.cl v.imprint) = EPicR.cls (d.L.pull (edges M p)).dual := by
  rw [← d.L.pull_dual, ← EPicR.pull_cls]
  rw [res, Farm.cl, LinearMap.comp_apply, ← EPicR.pull_comp,
    EStamp.Vertical.imprint, VDivR.cls_of]
  rfl

lemma width {ι : Type} [Fintype ι] (r : ι → ℝ) :
    r = ∑ i, r i • Regalia.kronecker i := by
  classical
  ext i
  rw [Finset.sum_apply]
  simp [Regalia.kronecker]

lemma earn_weight {X : Space R.k} {G : GD X}
    {p : VDivR M.param} {g : (Face M p).space ⟶ X} (m : (grp M p).Map G g)
    (P : S.Panel → EPicR G) (e : ∀ k, EPicR.pull m (P k) = pay M p k)
    (r : S.Panel → ℝ) :
    EPicR.pull m (weight r P) = res M p (M.hrz r) := by
  conv_rhs => rw [width r]
  simp only [weight,map_sum,map_smul,e]

end Face
end

/-!
The two geometric exhibits produced by clipping a parcel.
* Marked support lands in marker.
* Remainder support gets an exceptional direction.
Also, to finance all that is needed is a fixed aperture on the
exceptional space.
-/

section

open AG
variable {R : Roster} {S : Shape R} {Z : Space (WittVector R.p R.k)}
  {Seal : Setting R → Type} {j : S.Panel}
open Space _root_.CategoryTheory _root_.WittVector

variable {b : Book Z j Seal} {bare : Brocade S} {L : Panels S Z}
  {A : Ordnance S} {c : Seal A.D} {c₀ : bare.Seal A.D} {n : ℕ+}
  {U V : Set A.D.Stone} {X Y : A.Rig} {I : QIdeal Z}

namespace Ticket
variable (t : Ticket b I A c n U X)

abbrev rest : VDivR X.farm.param := t.parcel.fee - t.fee

lemma sub_rest (h : X.farm.Day S.dim) : X.farm.supp t.rest ⊆ X.farm.supp t.parcel.fee :=
  supp_mono h (t.residual h) (by rw [sub_sub_cancel]; exact t.eff)

lemma remainder_stamp (h : X.farm.Day S.dim) :
    ∃ (e : EStamp X.farm.gd) (v : e.Vertical X.farm.param),
      (t.d.mul e).Same t.parcel.u ∧ v.imprint = t.rest := by
  obtain ⟨e,se⟩ := remainder t.parcel.vertical t.vertical h.rows.some h.good (t.residual h)
  have v : (t.d.mul e).Vertical X.farm.param := by
    intro _ x hx
    rw [se.ideal]
    exact t.parcel.vertical x hx
  have ev := (EStamp.mul_vertical_iff.mp v).2
  refine ⟨e,ev,se,eq_sub_of_add_eq' ?_⟩
  exact (t.vertical.imprint_mul ev).symm.trans (v.imprint_congr _ se)

end Ticket

section

variable {Y : Space R.k} {H : GD Y}

/-- An equivariant exceptional direction. -/
structure PointsTo (Q : QC Z) (g : Y ⟶ Z.baseChange constantCoeff)
    (m : H.Map (GD.discrete _) g) (l : ELine H) where
  quotient : Exception.Src g Q ⟶ l.sheaf.val
  onto : QC.Surjective quotient
  equiv {B} {y y' : Y B} {a} (r : H.Edge a y y') (hg : g.app y = g.app y')
    (n : (Exception.Src g Q).obj y) :
    quotient.app y' (Exception.cross Q hg n) = l.sheaf.act r (quotient.app y n)

end

namespace Season

variable [ChartedAPI R.k] [LandAPI S] [FpqcSheaf (Z.baseChange constantCoeff)]
  (s : Season b bare A c c₀ n L)
  (t : Ticket b I A c n U X)

include s

lemma land : ∃ l : Face.Look X.farm t.fee t.parcel.w L,
    ∀ ⦃B⦄ (y : (Face X.farm t.fee).space B), I.val (l.g.app y) = ⊥ := by
  have h := s.day X
  obtain ⟨l⟩ := Face.has_look h X.nice.charted t.parcel.vertical
    (s.assets.face t.parcel.stock _) t.eff (t.sub h)
  refine ⟨l, fun _ y => ?_⟩
  exact (t.cut.surface_ideal t.parcel.cap (arena s.body X).toHall l.surface l.ends y).trans
    ((Face.surface h t.vertical le_rfl).van y)

lemma lift_rest {Q : QC Z} (i : Q ⟶ QC.unit Z) (hi : QC.imageIdeal i = I) :
    ∃ l : Face.Look X.farm t.rest t.parcel.w L,
      Nonempty (PointsTo Q l.g l.map (t.d.L.pull (Face.edges _ _))) := by
  have h := s.day X
  have c := arena s.body X
  obtain ⟨l⟩ := Face.has_look h X.nice.charted t.parcel.vertical
    (s.assets.face t.parcel.stock _) (t.residual h) (t.sub_rest h)
  obtain ⟨e,v,se,hv⟩ := t.remainder_stamp h
  have cut : Cut t.parcel.w (QC.imageIdeal i) t.d := hi.symm ▸ t.cut
  have k : Exception t.parcel.w i t.d e (Face.f X.farm t.rest) l.g :=
    ⟨⟨_,t.parcel.cap⟩,cut,se.ideal,Face.surface h v (by rw [hv]),l.ends⟩
  obtain ⟨F,hF⟩ := k.exists_direction c.toHall
  exact ⟨l,⟨F,hF.onto c.toHall,fun r => hF.edge c (r.push (Face.edges _ _))⟩⟩

end Season

/-- A witness to funding the residual support by the universal
exceptional space, using desk classes `P` (panels, fee). -/
structure Payoff (t : Ticket b I A c n U X)
    {Y : Space R.k} {H : GD Y} (P : Option S.Panel → EPicR H) where
  g : (Face X.farm t.rest).space ⟶ Y
  map : (Face.grp X.farm t.rest).Map H g
  panel : ∀ k, EPicR.pull map (P (some k)) = Face.pay X.farm t.rest k
  fee : EPicR.pull map (P none) = Face.res X.farm t.rest (X.farm.cl t.fee)

def Credit {Y : Space R.k} {H : GD Y} {ι : Type} [Fintype ι]
    (P : Option ι → EPicR H) (r : ι → ℝ) : Prop :=
  weight r (fun k => P (some k)) - P none ∈ H.weak

open Filter _root_.Topology in
lemma shrink (r : S.Panel → ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ κ, 0 < κ ∧ κ ≤ δ ∧ S.ValidWidth (S.principal - κ • r) := by
  have ev : ∀ᶠ (κ : ℝ) in 𝓝 0, S.ValidWidth (S.principal - κ • r) := by
    unfold Shape.ValidWidth
    rw [eventually_all]
    intro i
    have hh : Continuous (fun κ : ℝ => fun j => (S.principal - κ • r) ⟨i,j⟩) :=
      continuous_pi (fun _ => (continuous_apply _).comp
        (continuous_const.sub (continuous_id.smul continuous_const)))
    apply (hh.tendsto 0).eventually
    simpa using (S.valid_principal i).eventually
  have e : ∀ᶠ (κ : ℝ) in 𝓝[>] 0,
      0 < κ ∧ κ ≤ δ ∧ S.ValidWidth (S.principal - κ • r) :=
    Eventually.and self_mem_nhdsWithin
      ((eventually_le_nhds hd).and ev |>.filter_mono nhdsWithin_le_nhds)
  exact e.exists

/-- Shrinking a bare aperture, allocating a little (uniform)
panel width to finance the exceptional direction. -/
lemma Payoff.funded {t : Ticket b I A c n U X}
    {Y : Space R.k} {H : GD Y} {P : Option S.Panel → EPicR H}
    (p : Payoff t P) (s : Season b bare A c c₀ n L)
    {r : S.Panel → ℝ} (cr : Credit P r) {κ : ℝ}
    (hk : 0 ≤ κ) (ha : κ ≤ bare.aperture)
    (hd : S.ValidWidth (S.principal - κ • r)) : Funded κ t := by
  have h := s.day X
  have hw := s.body.width X.cell S.valid_principal
  apply Face.finance_edge h (t.residual h) hk (finance_mono hk ha hw
    (s.trade.fund (s.priced t.parcel)))
  let W := (Face.grp X.farm t.rest).weak
  let f := Face.res X.farm t.rest
  have e : κ • (f (X.farm.hrz r) - f (X.farm.cl t.fee)) ∈ W := by
    have g : EPicR.pull p.map (weight r (fun k => P (some k)) - P none) ∈ W :=
      GD.weak_pull p.map cr
    rw [map_sub,p.fee,Face.earn_weight _ _ p.panel] at g
    exact W.smul_mem' ⟨_,hk⟩ g
  have w : f (X.farm.hrz (S.principal - κ • r)) ∈ W :=
    GD.weak_pull (Face.incl _ _) (s.body.width X.cell hd)
  have := W.add_mem w e
  rw [map_sub, map_sub, map_smul, map_smul, smul_sub, ← add_sub_assoc, sub_add_cancel] at this
  rw [map_sub,map_smul]
  exact this

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
