module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Vertex
public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.ExteriorSpectra
import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Polynomial
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Rational
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.StableRoots
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.RootBound

/-!
# Peeling the first segment

Exterior powers tell us the extremal slope has a uniform length
(multiplicity with simultaneous attainment at all embeddings) at every
good prime. A maximal summand on that slope must account for the whole
length: if it came up short we'd have a root attaining in the complement
at every good prime, so we could expand the summand by the vertex
argument. Hence both summands still have rational spectra.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open Langlands

set_option autoImplicit false

open _root_.Filter Langlands.FRep

variable {p : ℕ} [Fact p.Prime]
    {X U Y : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} {v : FinPlace ℚ}

/-! ## Packets (rational bounded spectra) -/

section

structure Packet (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ))
    (r : ℝ) (s : Multiset (QpBar p)) : Prop where
  over : RootsOver ι E s
  integral : ∀ x ∈ s, IsIntegral ℤ x
  bound : ∀ x ∈ s, AllNormLe x r

lemma Extremal.packet (h : Extremal X ι E β) (hv : X.BigGood v) :
    Packet ι E ((v.q : ℝ)^β) (X.aFrobRoots v) :=
  ⟨h.toRecognized.roots hv, h.integral v hv, h.bound v hv⟩

lemma recognize [RecognitionTheorem] (ok : X.TraceOK) (fin : FiniteDimensional ℚ E)
    (hb : 0 ≤ β)
    (pckt : ∀ᶠ v in cofinite, Packet ι E ((v.q : ℝ)^β) (X.aFrobRoots v)) :
    X.Recognized ι E β := by
  apply RecognitionTheorem.arithmetic ok
  apply IntegralBound.arithmeticBound
  refine integralBound_iff.mpr ⟨fin,hb,?_,traceGrowth_of_roots ?_⟩
  · exact pckt.degreeOne.mono fun _ hv => descent_aFrobTrace_of_roots hv.over
  · exact pckt.degreeOne.mono fun _ hv x hx => ⟨hv.integral x hx, hv.bound x hx⟩

open scoped Classical

variable {r : ℝ} {s t : Multiset (QpBar p)}

lemma Packet.sub (h : Packet ι E r s) (sub : t ⊆ s)
    (over : RootsOver ι E t) : Packet ι E r t :=
  ⟨over,fun _ hx => h.integral _ (sub hx),fun _ hx => h.bound _ (sub hx)⟩

lemma Packet.split (h : Packet ι E r (s + t)) (edge : ∀ x ∈ s, HasAllNorm x r)
    (off : ∀ x ∈ t, ¬ HasAllNorm x r) :
    Packet ι E r s ∧ Packet ι E r t := by
  have filt : ((s + t).filter fun x => HasAllNorm x r) = s := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr edge, Multiset.filter_eq_nil.mpr off,
      add_zero]
  constructor
  · exact h.sub (fun _ hx => Multiset.mem_add.mpr (.inl hx)) (filt ▸ filter_over h.over r)
  · apply h.sub (fun _ hx => Multiset.mem_add.mpr (.inr hx))
    intro j hj
    obtain ⟨m,hi,hj⟩ := h.over j hj
    obtain ⟨c,eq⟩ := exists_add_of_le (Multiset.filter_le (fun x => HasAllNorm x r) m)
    have extract (f : AlgClosure ℚ →+* QpBar p) (hf : m.map f = s + t) : c.map f = t := by
      apply add_left_cancel (a := s)
      calc
        _ = ((m.filter fun x => HasAllNorm x r).map f) + c.map f := by
          rw [← filter_pure_map, hf, filt]
        _ = _ := by rw [← Multiset.map_add, ← eq,hf]
    exact ⟨c,extract ι hi,extract j hj⟩

lemma Packet.compound (h : Packet ι E r s) (k : ℕ) :
    Packet ι E (r^k) ((s.powersetCard k).map Multiset.prod) := by
  constructor
  · intro j hj
    obtain ⟨m,hi,hj⟩ := h.over j hj
    have eq (f : AlgClosure ℚ →+* QpBar p) (hf : m.map f = s) :
        ((m.powersetCard k).map Multiset.prod).map f =
          (s.powersetCard k).map Multiset.prod := by
      rw [← hf, Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
      simp only [Function.comp_def, map_multiset_prod]
    exact ⟨_,eq ι hi,eq j hj⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨le,_⟩ := Multiset.mem_powersetCard.mp ht
    exact (integralClosure ℤ (QpBar p)).multiset_prod_mem fun _ hm =>
      h.integral _ (Multiset.mem_of_le le hm)
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨le,rfl⟩ := Multiset.mem_powersetCard.mp ht
    exact AllNormLe.multiset_prod fun _ hm => h.bound _ (Multiset.mem_of_le le hm)

end

/-! ## Recurrence near the onset of the polygon

If the top positive extremal slope is attained with given multiplicity at
one good prime, then for every good prime the same slope occurs
with (at least) that multiplicity. Here attainment means with the specified
absolute value in all embeddings at once. -/

section

open Propagation
open scoped Classical

lemma spark (att : Attainment) (h : Extremal X ι E β) (hb : 0 < β)
    (hv : X.BigGood v) : Spark X β v := by
  obtain ⟨f⟩ := rational att h hb
  obtain ⟨x,hx,pure⟩ := pure_root h f hv (att h hb _ hv)
  exact ⟨_,hx,pure.map ι⟩

lemma extremal_of_spark (ok : X.TraceOK) (normal : Normal ℚ E)
    (b : X.Recognized ι E β) (hv : X.BigGood v) (sp : Spark X β v) :
    Extremal X ι E β := by
  obtain ⟨x,hx,pure⟩ := sp
  refine ⟨ok,b,normal,fun {t} bt => ?_⟩
  have q : (1 : ℝ) < v.q := by exact_mod_cast v.one_lt_q
  let σ := (exists_padic_complex_equiv p).some.toRingHom
  exact (Real.rpow_le_rpow_left_iff q).mp
    ((pure.map σ).norm.symm.le.trans ((bt.bound v hv x hx).map σ).norm_le)

def length (X : FRep (QpBar p) (AbsGal ℚ)) (β : ℝ) (v : FinPlace ℚ) : ℕ :=
  ((X.aFrobRoots v).filter fun x => HasAllNorm x ((v.q : ℝ)^β)).card

lemma length_pos : 0 < length X β v ↔ Spark X β v := by
  simp [length, Spark, Multiset.card_pos_iff_exists_mem]

private lemma prod_iff {r : ℝ} (pos : 0 < r) {s : Multiset (QpBar p)}
    (upper : ∀ x ∈ s, AllNormLe x r) :
    HasAllNorm s.prod (r ^ s.card) ↔ ∀ x ∈ s, HasAllNorm x r := by
  constructor
  · intro pure x hx
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons] at pure
    have nz : x * t.prod ≠ 0 := fun e =>
      (show r * r ^ t.card ≠ 0 by positivity) (pure.unique (e ▸ hasAllNorm_zero))
    obtain ⟨xn,tn⟩ := mul_ne_zero_iff.mp nz
    simp only [Multiset.mem_cons, forall_eq_or_imp] at upper
    refine equal_bound pos x xn upper.1 ?_
    have := (AllNormLe.multiset_prod upper.2).mul pure.inv.le
    simpa only [mul_inv_rev, mul_inv_cancel_left₀ tn,
      mul_inv_cancel_left₀ (pow_ne_zero _ pos.ne')] using this
  · clear upper
    induction s using Multiset.induction with
    | empty => simpa using (hasAllNorm_one (k := QpBar p))
    | cons x s ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp, Multiset.prod_cons,
        Multiset.card_cons, pow_succ']
      exact fun h => h.1.mul (ih h.2)

lemma exterior_spark (h : Extremal X ι E β) (hv : X.BigGood v) (k : ℕ) :
    Spark (X.exterior k) (β * k) v ↔ k ≤ length X β v := by
  have qp : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
  let s := X.aFrobRoots v
  let r := (v.q : ℝ)^β
  let edge := s.filter fun x => HasAllNorm x r
  rw [Spark,aFrobRoots,roots_exterior,Real.rpow_mul_natCast qp.le]
  have iff {t : Multiset (QpBar p)} (le : t ≤ s) (card : t.card = k) :
      HasAllNorm t.prod (r ^ k) ↔ t ≤ edge := by
    rw [← card, prod_iff (Real.rpow_pos_of_pos qp _) (fun x hx =>
      h.bound v hv x (Multiset.mem_of_le le hx))]
    exact (Multiset.le_filter.trans (and_iff_right le)).symm
  constructor
  · rintro ⟨x,hx,pure⟩
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨le,card⟩ := Multiset.mem_powersetCard.mp ht
    exact card.ge.trans (Multiset.card_le_card ((iff le card).mp pure))
  · intro hn
    have pos : 0 < (edge.powersetCard k).card := by
      rw [Multiset.card_powersetCard]
      exact Nat.choose_pos hn
    obtain ⟨t,ht⟩ := Multiset.card_pos_iff_exists_mem.mp pos
    obtain ⟨te,card⟩ := Multiset.mem_powersetCard.mp ht
    have le : t ≤ s := te.trans (Multiset.filter_le ..)
    exact ⟨_,Multiset.mem_map.mpr ⟨_,Multiset.mem_powersetCard.mpr ⟨le,card⟩,rfl⟩,
      (iff le card).mpr te⟩

variable (law : TensorLaw (QpBar p) (AbsGal ℚ))

include law

private lemma tensor_trace (h : X.TraceOK) (t : X.TensorGenerated Y) : Y.TraceOK := by
  induction t with
  | self => exact h
  | one => exact traceOK_one
  | prod _ _ a b => exact a.prod b
  | tensor _ _ a b =>
    exact ⟨a.isContinuous.tensor b.isContinuous, a.finitelyRamified.tensor b.finitelyRamified,
      law _ _ a.semisimple b.semisimple⟩
  | dual _ a => exact a.dual
  | sub _ i a => exact a.of_embeds i

/-- The multiplicity seen at any one good place is a lower bound everywhere good. -/
theorem length_recur [RecognitionTheorem] (att : Attainment)
    (h : Extremal X ι E β) (hb : 0 < β) (hv : X.BigGood v)
    {w} (hw : X.BigGood w) :
    length X β v ≤ length X β w := by
  let k := length X β v
  have hk : 0 < k := length_pos.mpr (spark att h hb hv)
  have t : X.TensorGenerated (X.exterior k) := .exterior .self k
  have ok := tensor_trace law h.toTraceOK t
  have pos : 0 < β * k := by positivity
  have ex : Extremal (X.exterior k) ι E (β*k) := by
    refine extremal_of_spark ok h.normal (recognize ok h.finite pos.le ?_)
      (hv.tensorGenerated t) ((exterior_spark h hv k).mpr le_rfl)
    filter_upwards [h.good] with w hw
    rw [Real.rpow_mul_natCast (by positivity), aFrobRoots, roots_exterior]
    exact (h.packet hw).compound k
  exact (exterior_spark h hw k).mp (spark att ex pos (hw.tensorGenerated t))

/-- Thus the top segment is visible, with one common positive length. -/
lemma segment [RecognitionTheorem] (att : Attainment)
    (h : Extremal X ι E β) (hb : 0 < β) :
    ∃ k, 0 < k ∧ ∀ v, X.BigGood v → length X β v = k := by
  obtain ⟨w,hw⟩ := h.good.exists
  exact ⟨_, length_pos.mpr (spark att h hb hw), fun _ hv =>
    (length_recur law att h hb hv hw).antisymm (length_recur law att h hb hw hv)⟩

end

/-! ## Peeling -/

open scoped Classical

private lemma maximal_piece (ss : X.Semisimple) (β : ℝ) :
    ∃ U Y, OnFace X U β ∧ U.SES X Y ∧
      ∀ Z, OnFace X Z β → Z.IsSubquotient Y → ¬ Z.Simple := by
  have start : ∃ n, ∃ U Y, OnFace X U β ∧ U.SES X Y ∧ Y.dim = n := by
    refine ⟨_,0,X,?_,(ses_prod 0 X).congr (.refl _) X.zero_prod (.refl _),rfl⟩
    intro v hv
    simp [aFrobRoots]
  obtain ⟨U,Y,uf,ses,eq⟩ := Nat.find_spec start
  refine ⟨U,Y,uf,ses,fun Z zf sub sim => ?_⟩
  have ys := (ses.semisimple ss).2
  obtain ⟨W,z⟩ := (sub.embeds ys).exists_ses
  have iso : X.Iso ((U.prod Z).prod W) :=
    ((ses.split ss).trans ((Iso.refl U).prod (z.split ys))).trans
      (prod_assoc U Z W).symm
  have face : OnFace X (U.prod Z) β := by
    intro v hv x
    rw [aFrobRoots,roots_prod,Multiset.mem_add]
    exact fun hx => hx.elim (uf v hv x) (zf v hv x)
  have le : Nat.find start ≤ W.dim := Nat.find_min' start
    ⟨_,_,face,(ses_prod _ _).congr (.refl _) iso.symm (.refl _),rfl⟩
  rw [← eq,z.dim] at le
  exact (Nat.lt_add_of_pos_left sim.dim_pos).not_ge le

private lemma length_split (face : OnFace X U β) (ses : U.SES X Y) (hv : X.BigGood v) :
    length X β v = U.dim + length Y β v := by
  have f := face v hv
  unfold aFrobRoots at f
  rw [length, aFrobRoots, ses.roots, Multiset.filter_add,
    Multiset.filter_eq_self.mpr f, Multiset.card_add, card_roots]
  rfl

public theorem peel [RecognitionTheorem] [WeightCyclo] [PNT.FrobeniusDensity]
    (num : NumberInput) (att : Attainment)
    (law : Propagation.TensorLaw (QpBar p) (AbsGal ℚ))
    (h : Extremal X ι E β) (hb : 0 < β) :
    ¬ X.BigGoodPrime p ∧
      ∃ U Y, OnFace X U β ∧ U.SES X Y ∧ 0 < U.dim ∧
        U.Recognized ι E β ∧ Y.Recognized ι E β := by
  obtain ⟨k,hk,len⟩ := segment law att h hb
  have sparks := h.good.mono fun v hv => length_pos.mp ((len v hv).symm ▸ hk)
  refine ⟨(vertex_piece law h num att hb (.refl X) sparks).1,?_⟩
  obtain ⟨U,Y,face,ses,max⟩ := maximal_piece h.semisimple β
  have excess (v) (hv : X.BigGood v) : U.dim < k ↔ Spark Y β v := by
    rw [← len v hv,length_split face ses hv,Nat.lt_add_right_iff_pos,length_pos]
  have full : k ≤ U.dim := by
    by_contra! short
    have lit := h.good.mono fun v hv => (excess v hv).mp short
    obtain ⟨Z,sub,sim,onZ⟩ :=
      (vertex_piece law h num att hb ses.isSubquotient_right lit).2
    exact max Z onZ sub sim
  have pos := hk.trans_le full
  have packs : ∀ᶠ v in cofinite,
      Packet ι E ((v.q : ℝ)^β) (U.aFrobRoots v) ∧ Packet ι E ((v.q : ℝ)^β) (Y.aFrobRoots v) := by
    filter_upwards [h.good] with v hv
    have pkt := h.packet hv
    rw [aFrobRoots,ses.roots] at pkt
    exact pkt.split (face v hv) fun x hx t => full.not_gt ((excess v hv).mpr ⟨x,hx,t⟩)
  have u := h.toTraceOK.of_subquotient ses.isSubquotient_left
  have y := h.toTraceOK.of_subquotient ses.isSubquotient_right
  exact ⟨U,Y,face,ses,pos,recognize u h.finite hb.le (packs.mono fun _ p => p.1),
    recognize y h.finite hb.le (packs.mono fun _ p => p.2)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
