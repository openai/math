module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Roast
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Waking the print

A print on an attested fee surface. When the fee box is already
saturated we have a vertical stake for each tip; thus only pricing is
needed to earn the full award.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Insertion Wall

namespace Ward

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Farm O}
  {X : Type*}

def readTip (w : Ward Y X) (t : Tip (VDivR Y.param)) (x : X) : Tip ℝ :=
  t.map (fun d => w.fee d x)

variable {w : Ward Y X} {D : Set X}

lemma Attests.maintains (h : w.Attests D)
    (P : (VDivR Y.param → ℝ) → Prop) (hp : IsClosed {e | P e})
    (hall : ∀ z : Y.param.Touch, P (fun d => w.depth * z.eval d))
    {x : X} (hx : x ∈ D) :
    P (fun d => w.fee d x) :=
  closure_minimal (Set.range_subset_iff.mpr hall) hp (h x hx)

variable [TopologicalSpace X]

lemma Ready.fee_lt_open (r : w.Ready D) (a b) :
    IsOpen {x ∈ D | w.fee a x < w.fee b x} := by
  convert (r.soft (b-a)).isOpen 0 le_rfl using 1
  ext x
  refine and_congr_right fun hx => ?_
  have e := r.add (b-a) a x hx
  rw [sub_add_cancel] at e
  rw [e,lt_add_iff_pos_left]

lemma Ready.fee_ne_open (r : w.Ready D) (a b) :
    IsOpen {x ∈ D | w.fee a x ≠ w.fee b x} := by
  convert (r.fee_lt_open a b).union (r.fee_lt_open b a) using 1
  ext x
  exact (and_congr_right (fun _ => ne_iff_lt_or_gt)).trans and_or_left

lemma Ready.active_open (r : w.Ready D) (t : Tip (VDivR Y.param)) :
    IsOpen {x ∈ D | ¬ (w.readTip t x).Flat} := by
  convert (r.fee_ne_open t.apex t.shallow).union (r.fee_ne_open t.apex t.deep) using 1
  ext x
  exact (and_congr_right (fun _ => not_and_or)).trans and_or_left

variable {t : Tip (VDivR Y.param)} {x : X}

lemma Ready.readTip_lower (r : w.Ready D) (hx : x ∈ D) (δ) :
    (w.readTip t x).lower δ = w.fee (t.lower δ) x := by
  simp only [Tip.lower,readTip,Tip.map,r.add _ _ x hx,r.smul _ _ x hx,smul_eq_mul]

lemma Ready.readTip_upper (r : w.Ready D) (hx : x ∈ D) (δ) :
    (w.readTip t x).upper δ = w.fee (t.upper δ) x := by
  simp only [Tip.upper,readTip,Tip.map,r.add _ _ x hx,r.smul _ _ x hx,smul_eq_mul]

end Ward

private lemma flat_closed {V : Type*} (t : Tip V) :
    IsClosed {e : V → ℝ | (t.map e).Flat} :=
  let c := continuous_apply (A := fun _ => ℝ) (ι := V)
  (isClosed_eq (c t.apex) (c t.shallow)).inter (isClosed_eq (c t.apex) (c t.deep))

private lemma good_closed {V : Type*} (t : Tip V) (κ) :
    IsClosed {e : V → ℝ | (t.map e).Good κ} := by
  have a := continuous_apply (A := fun _ => ℝ) t.apex
  have b := continuous_apply (A := fun _ => ℝ) t.shallow
  have d := continuous_apply (A := fun _ => ℝ) t.deep
  have h := (isClosed_le a b).union (isClosed_le (continuous_const (y := κ)) (a.sub d))
  convert (isClosed_le b a).inter
    ((isClosed_le (a.sub b) (continuous_const (y := κ))).inter
      ((isClosed_le d a).inter
        ((isClosed_le (a.sub d) (continuous_const (y := 2*κ))).inter h))) using 1
  ext e
  constructor
  · rintro ⟨a,b,c,d,s⟩
    exact ⟨a,b,c,d,(le_or_gt (e t.apex) (e t.shallow)).imp_right s⟩
  · rintro ⟨a,b,c,d,s⟩
    exact ⟨a,b,c,d,fun lt => s.resolve_left lt.not_ge⟩

private lemma soft_eq {X : Type*} [TopologicalSpace X] {D : Set X} {f g : X → ℝ}
    (h : Soft D f) (e : Set.EqOn f g D) : Soft D g := by
  obtain ⟨H,hH⟩ := h.above
  refine ⟨⟨H,fun x hx => (e hx).symm.trans_le (hH x hx)⟩,fun c hc => ?_⟩
  convert h.isOpen c hc using 1
  ext x
  exact and_congr_right fun hx => by rw [e hx]

namespace Wall.Farm

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Farm O}
  {X K : Type*}

def Print.roast (p : Y.Print K) (D : Set X) (w : Ward Y X) (markup : ℝ) : Point.Roast X K where
  E := D
  top x := w.fee p.top x + markup
  tip k := w.readTip (p.tip k)

variable [TopologicalSpace X] {A B : Type*}
  [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  [Lattice B] [Ranked B] [Lowers B] [OrderBot B]
  {P : Surface X A} {Q : Surface X B} {D : Set X} {w : Ward Y X}
  {t : Tip (VDivR Y.param)} {κ δ H : ℝ} {cap : VDivR Y.param}

lemma InTip.bids {d} (h : Y.InTip d w.L cap)
    (r : w.Ready D) (a : w.Attests D) (rich : Q.Rich D)
    (paid : w.PaidUpThrough Q D cap) (bd : ∀ x ∈ D, w.fee cap x ≤ H)
    {f : X → ℝ} (e : Set.EqOn (w.fee d) f D) :
    Bid Q (w.tab Q D d) D f H ∧
      rk (w.tab Q D d) = w.σ * w.C.delta w.depth w.L 0 d := by
  refine ⟨⟨soft_eq (r.soft d) e, (rich.forms (r.soft d)).congr e, fun x hx => ?_⟩,
    paid d h.weak (fun _ => ⟨h.nonneg _,h.bound _⟩)⟩
  rw [← e hx]
  have h' := a.maintains (fun e => e d ≤ e cap)
    (isClosed_le (continuous_apply d) (continuous_apply cap))
    (fun z => mul_le_mul_of_nonneg_left (h.bound z) r.depth_pos.le) hx
  exact h'.trans (bd x hx)

lemma VTip.stake (h : Y.VTip t κ w.L cap)
    (r : w.Ready D) (a : w.Attests D) (rich : Q.Rich D)
    (paid : w.PaidUpThrough Q D cap) (bd : ∀ x ∈ D, w.fee cap x ≤ H)
    (hd : 0 ≤ δ) (hδ : 0 ≤ 1 - δ - δ^2)
    (s : Point.Roast X K) (k : K)
    (he : s.E = D)
    (e : Set.EqOn (s.tip k) (w.readTip t) D) :
    s.Stake Q k δ (w.depth * κ) H
      (w.σ * w.C.delta w.depth w.L (t.lower δ) (t.upper δ)) := by
  subst D
  refine ⟨fun x hx => ?_, ?_, mul_nonneg r.depth_pos.le h.nonneg⟩
  · rw [e hx]
    exact a.maintains _ (good_closed t (w.depth * κ))
      (fun z => (h.good z).change_unit r.depth_pos) hx
  · obtain ⟨lo,hlo⟩ := (h.lower hd hδ).bids r a rich paid bd
      (f := fun x => (s.tip k x).lower δ) (fun x hx => by dsimp; rw [e hx,r.readTip_lower hx])
    obtain ⟨up,hup⟩ := (h.upper hd hδ).bids r a rich paid bd
      (f := fun x => (s.tip k x).upper δ) (fun x hx => by dsimp; rw [e hx,r.readTip_upper hx])
    refine ⟨_,_,lo,up,?_⟩
    rw [gap_eq, le_sub_iff_add_le', hlo, ← mul_add,r.honest.delta_trans, ← hup]
    exact rk_mono le_sup_left

variable {p : Y.Print K} {m : ℝ}

lemma Print.Valid.good (h : p.Valid κ w.L cap) (r : w.Ready D) (a : w.Attests D)
    (bd : ∀ x ∈ (p.roast D w m).hall, w.fee p.top x + m ≤ H) :
    (p.roast D w m).Good H := by
  let s := p.roast D w m
  have ho (k) : IsOpen (s.region k) := r.active_open _
  refine ⟨?_,bd,ho,?_⟩
  · let d := (m / w.depth) • VDivR.scalar Y.param
    refine soft_eq ((r.soft (p.top + d)).restrict (isOpen_iUnion ho) s.halls) ?_
    intro x hx
    have hx' : x ∈ D := s.halls hx
    rw [r.add _ _ _ hx', r.smul _ _ _ hx', r.scalar _ hx', div_mul_cancel₀ _ r.depth_pos.ne']
    rfl
  · intro k l x hx hy
    by_contra ne
    have e := a.maintains (fun e => ((p.tip k).map e).Flat ∨ ((p.tip l).map e).Flat)
      ((flat_closed _).union (flat_closed _)) ?_ hx.1
    · exact e.elim hx.2 hy.2
    · intro z
      by_cases hk : ((p.tip k).map z.eval).Flat
      · exact Or.inl (hk.also (w.depth * ·))
      · have hl : ((p.tip l).map z.eval).Flat := by_contra fun hn => ne (h.excl hk hn)
        exact Or.inr (hl.also (w.depth * ·))

lemma Print.guarantee [Fintype K] {v}
    (h : p.Valid κ w.L cap) (ha : p.Award κ w.C w.L v)
    (r : w.Ready D) (a : w.Attests D) (rich : Q.Rich D)
    (paid : w.PaidUpThrough Q D cap) (bd : ∀ x ∈ D, w.fee cap x ≤ H)
    (hd : 0 ≤ δ) (hδ : 0 ≤ 1 - δ - δ^2) (m : ℝ) :
    let s := p.roast D w m
    P.Rich s.hall →
    (∀ x ∈ s.hall, w.fee p.top x + m ≤ H) →
    (∀ k, s.Earns P Q k δ (w.depth * κ) H) →
    w.σ * (δ * (w.depth * κ) * (1 - δ - δ^2)^w.C.dim * v) ≤
      clip (P.env s.hall s.top) ⊥ (raise δ (w.depth * κ)) := by
  intro s hp hb he
  have hs := h.good r a hb
  refine (mul_le_mul_of_nonneg_left (ha _ _ r.depth_pos.le hd hδ) r.nonneg).trans ?_
  rw [Finset.mul_sum]
  exact (hs.law hp _).le_clip _ fun k =>
    hs.gain hp hd (he k) ((h.backs k).stake r a rich paid bd hd hδ s k rfl (fun _ _ => rfl))

end Wall.Farm

end OAI.NumberTheory.Langlands.LatticeModifications
