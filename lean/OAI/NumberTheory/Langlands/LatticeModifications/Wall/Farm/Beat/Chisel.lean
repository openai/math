module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat.Plectrum
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Air.Linearize
import OAI.NumberTheory.Langlands.AG.CartierDense
import OAI.NumberTheory.Langlands.AG.EStamp.Stamp
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Certifying etched zones

On a model principalizing the clipped ideal J, write d for its
divisor and B for the ideal left after dividing the band ideal j by d.
On the guarded zone this leftover ideal has strictly positive
valuation. The same closed bad locus persists over bill sources
(using Cartier cancellation to see invariance). But tiny's one-entry
clip gives a residual section trivializing the line on that locus.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
open _root_.CategoryTheory AG Space Tiny

section
variable {k : Type} [Field k] {X : Space k}

lemma cancel [ChartedAPI k] (cx : Charted X) (D : QIdeal.Stamp X)
    (hd : Dense D.ideal.good) {I J : QIdeal X}
    (h : D.ideal * I = D.ideal * J) : I.vanishing = J.vanishing := by
  obtain ⟨U,a,u,s⟩ := cx.atlas
  have e := u.etale.smooth
  have de : Dense (D.pull a).ideal.good := by
    rw [QIdeal.Stamp.ideal_pull, QIdeal.good_pull]
    exact hd.preimage (e.flat.isOpenMap e.locallyFinitePresentation)
  have := u.domain.qcSepScheme
  ext x
  obtain ⟨p,rfl⟩ := s x
  obtain ⟨A,y,_,⟨q,rfl⟩,t,reg,eq⟩ :=
    QIdeal.cartier_dense u.domain.charted.reduced (D.pull a).fg (D.pull a).principal de p
  change D.ideal.val (a.app y) = _ at eq
  have g := congrArg (fun L => QIdeal.val L (a.app y)) h
  change _ * _ = _ * _ at g
  rw [eq] at g
  have reflect {B C : Ideal A} (h : Ideal.span {t} * B ≤ Ideal.span {t} * C) : B ≤ C := by
    intro z hz
    obtain ⟨w,hw,e⟩ := Ideal.span_singleton_mul_le_span_singleton_mul.mp h z hz
    rwa [reg.left e]
  change I.val (a.app y) ≤ q.asIdeal ↔ J.val (a.app y) ≤ q.asIdeal
  rw [le_antisymm (reflect g.le) (reflect g.ge)]
variable {G : GD X} {t : Parameter G}

lemma stable_factor [ChartedAPI k] {D : EStamp G} (air : D.stamp.Air G)
    {B : QIdeal X} (h : G.KeepsIdeal (D.stamp.ideal * B)) :
    G.Stable B.vanishing := by
  intro x
  rw [← Set.mem_preimage, ← Set.mem_preimage (f := ptMap G.tgt),
    ← QIdeal.vanishing_pull, ← QIdeal.vanishing_pull]
  have ⟨c,o⟩ := air.airy.arr air.charted
  rw [cancel c (D.stamp.pull G.src) (J := B.pull G.tgt)]
  · rw [QIdeal.Stamp.ideal_pull,QIdeal.good_pull]
    exact air.dense.preimage o
  · unfold GD.KeepsIdeal at h
    rw [QIdeal.pull_mul,QIdeal.pull_mul, ← air.invariant] at h
    exact h

lemma vertical (D : EStamp G)
    (h : D.stamp.ideal.vanishing ⊆ t.sec.zeroSet) : D.Vertical t := by
  intro A x u
  by_contra ne
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ ne
  rw [← van_one] at h
  have a : (QIdeal.spanOne t.sec).val x ≤ m :=
    h (a := point x ⟨m,hm.isPrime⟩) le
  rw [QIdeal.val_spanOne, Ideal.span_singleton_le_iff_mem] at a
  exact hm.ne_top (m.eq_top_of_isUnit_mem a u)
lemma read_stamp {D : EStamp G} (h : D.Vertical t) (z : t.Touch) :
    z.eval (RealCoeff.of h.toVDiv) = z.A.vIdeal (D.stamp.ideal.val z.x) := by
  obtain ⟨b⟩ := QC.Line.Frame.nonempty D.stamp.L z.x
  rw [z.eval_of,D.stamp.val_frame b, ← D.stamp.coeff_sec b,z.A.vIdeal_span]
  · exact h.extends_sec.height _ z.hx b.dual
  · exact z.A.ι_eq_zero.not.mp (h.extends_sec.coeff_ne _ z.hx b.dual)

lemma factor_touch {I J B : QIdeal X} (e : I = J * B) (z : t.Touch)
    (h : z.A.vIdeal (J.val z.x) < z.A.vIdeal (I.val z.x)) :
    z.center ∈ B.vanishing := by
  apply IsLocalRing.le_maximalIdeal
  intro a
  rw [e,QIdeal.val_mul,a,Ideal.mul_top] at h
  exact lt_irrefl _ h

end

variable {R : Roster} {S : Shape R} {O P : Layer S} {X : Farm O} {Y : Farm P}
  {f : Y.Map X}

lemma van_pull (hf : f.Level)
    {J : QIdeal X.space} (s : J.vanishing ⊆ X.param.sec.zeroSet) :
    (J.pull f.map).vanishing ⊆ Y.param.sec.zeroSet := by
  have e : X.param.sec.pull f.map = Y.param.sec := by
    ext A x; exact hf.val x
  rw [← e,QIdeal.vanishing_pull]
  change _ ⊆ (X.param.sec.pull f.map).zeroSet
  rw [QC.Sec.zeroSet_pull]
  exact Set.preimage_mono s
lemma dense_pull (c : Y.Clear) (hf : f.Level)
    {J : QIdeal X.space} (s : J.vanishing ⊆ X.param.sec.zeroSet) :
    Dense (J.pull f.map).good :=
  c.dense.mono (Set.compl_subset_compl.mpr (van_pull hf s))

lemma keeps_pull (f : Y.Map X)
    {J : QIdeal X.space} (k : X.gd.KeepsIdeal J) : Y.gd.KeepsIdeal (J.pull f.map) := by
  have e : f.gdMap.arr ≫ X.gd.src = Y.gd.src ≫ f.map := by ext; exact f.gdMap.src _
  have t : f.gdMap.arr ≫ X.gd.tgt = Y.gd.tgt ≫ f.map := by ext; exact f.gdMap.tgt _
  have := k.pull f.gdMap.arr
  rw [e,t] at this
  exact this

namespace Hit
variable {s : Set X.special.space.Pt}
  {a : X.Accent} {n : Notch (groove X s)} (h : Hit a s n)

lemma stamp [StampAPI] (c : Y.Clear) (hf : f.Level)
    (p : f.Polishes h.J) :
    ∃ D : EStamp Y.gd, D.stamp.ideal = h.J.pull f.map ∧ D.stamp.Air Y.gd := by
  obtain ⟨D,e⟩ := p
  have u : D.Air Y.gd :=
    ⟨c.chart,c.airy, e.symm ▸ dense_pull c hf h.large.sub,
      e.symm ▸ keeps_pull f h.large.keeps⟩
  exact ⟨u.linearize,e,u⟩

lemma vanish_bill [ChartedAPI R.k]
    (cx : X.ClearBase) {L : EPicR X.special.gd}
    (ln : n.cls = EPicR.pull (X.special.gd.restrictMap _) L)
    (c : Y.Clear) (hf : f.Level)
    (D : EStamp Y.gd) (d : D.stamp.ideal = h.J.pull f.map) (air : D.stamp.Air Y.gd)
    {z : Y.param.Touch} (hz : f.drop hf z ∈ h.zone)
    (b : Y.special.gd.Bill) (sp : z.center ⤳ ptMap Y.spIncl b.pt) :
    b.eval (EPicR.pull f.special.gdMap L +
      n.rate • EPicR.pull Y.gdSp (EPicR.cls D.L)) = 0 := by
  have dense := dense_pull c hf h.sub
  obtain ⟨r⟩ := h.clip.ratio dense (fiber h.center c.chart _) (pb.isPullback ..).w.symm d
  have center : z.center ∈ r.B.vanishing := by
    refine factor_touch r.fac z ?_
    rw [d]
    exact hz
  have sat (p) : ptMap (b.f ≫ Y.spIncl) p ∈ r.B.vanishing := by
    have st : Y.gd.Stable r.B.vanishing :=
      stable_factor air (by rw [← r.fac]; exact keeps_pull f h.small.keeps)
    apply b.principal.range_subset (b.map.trans Y.gdSp) r.B.isClosed_vanishing st _
      (Set.mem_range_self p)
    rw [ptMap_comp]
    exact sp.mem_closed r.B.isClosed_vanishing center
  have bands (p) : ptMap (b.f ≫ f.special.map) p ∈ s := by
    have m : ptMap (b.f ≫ Y.spIncl) p ∈ (h.j.pull f.map).vanishing := by
      rw [r.fac]
      apply van_mono _ (sat p)
      intro _ x
      rw [QIdeal.val_mul]; exact Ideal.mul_le_right
    rw [QIdeal.vanishing_pull,h.small_vanishing,Set.mem_preimage,
      ← ptMap_comp,Category.assoc,← f.comm,← Category.assoc,ptMap_comp] at m
    obtain ⟨_,ms,e⟩ := m
    exact cx.closed.pt.injective e ▸ ms
  let v : Vocal s f := ⟨b,bands⟩
  refine v.silent h c ?_ D r ln sat
  have e : f.gdMap.arr ≫ X.gd.src = Y.gd.src ≫ f.map := by ext; exact f.gdMap.src _
  rw [e]
  change Dense ((h.I.pull f.map).pull Y.gd.src).good
  rw [QIdeal.good_pull]
  exact dense.preimage (c.airy.arr c.chart).2

public theorem certified [ChartedAPI R.k] [StampAPI]
    (cx : X.ClearBase) {L : EPicR X.special.gd}
    (ln : n.cls = EPicR.pull (X.special.gd.restrictMap _) L)
    {Z : Set X.param.Touch} (sub : Z ⊆ h.zone) :
    h.reed.Certified a L Z := by
  obtain ⟨q,rq⟩ := h.valid.rat
  refine ⟨h.large, ⟨q,rq.symm⟩, h.valid.pos, ?_⟩
  intro P Y c f hf p
  obtain ⟨D,d,air⟩ := h.stamp c hf p
  have v : D.Vertical Y.param :=
    vertical D (by rw [d]; exact van_pull hf h.large.sub)
  let w := RealCoeff.of v.toVDiv
  refine ⟨n.rate • w, ?_, ?_, ?_⟩
  · rw [rq, Rat.cast_smul_eq_qsmul]
    exact (RealCoeff.rational_of _).smul _
  · intro z
    rw [map_smul,read_stamp v,d]; rfl
  · have e : VDivR.cls w = - EPicR.cls D.L := by
      rw [VDivR.cls_of,EPicR.cls, ← map_neg]; rfl
    dsimp only
    rw [map_smul,cl,LinearMap.comp_apply,e,map_neg,smul_neg,sub_neg_eq_add]
    intro z hz
    have t := h.vanish_bill cx ln c hf D d air (sub hz)
    constructor
    · rintro _ sp b rfl
      exact (t b sp).ge
    · rintro _ sp b rfl
      rw [map_neg,t b sp,neg_zero]

end Hit
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
