module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PairScalar
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Changing the listening station

A pairing is unchanged if we can use the same partial arrows for
listening, the cones are transported, the listening charge is the
pullback of the new one, and the prices are aligned (bounded
displacement loss and mass ratio in the forward direction).

See P4 `pair:rules`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open _root_.CategoryTheory Filter Topology
open scoped Ac

section

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
variable {χ : C → ℝ} {ω : D → ℝ}

/-- Alignment of prices and charges for listening comparison. -/
structure Align (P : Price C) (Q : Price D) (F : C ⥤ D)
    (χ : C → ℝ) (ω : D → ℝ) (K : ℝ) : Prop where
  exact : TriCat.Exact F
  high {X} : P.High (7/8) X → Q.High (1/2) (F.obj X)
  mapsLow {X} : P.Low (1/8) X → Q.Low (1/2) (F.obj X)
  pull (X) : ω (F.obj X) = χ X
  charge : IsCharge ω
  nonneg : 0 ≤ K
  mass (X) : Q.mass (F.obj X) ≤ K * P.mass X
  bound (Y) : |ω Y| ≤ K * Q.mass Y


variable {F : C ⥤ D} {K : ℝ}

private lemma trim_low {H Y T M B : D} (w : IsCharge ω) (a : D.ext H Y T)
    (b : D.ext M T B) {c} (h : Q.High c H) (l : Q.Low c B) :
    ω (Q.lower c Y) = ω (Q.lower c M) + ω B := by
  have k := Q.cut c M
  obtain ⟨V,v,v'⟩ := k.ext.assoc b
  obtain ⟨X,x,x'⟩ := a.assoc' v
  have cut : Q.IsCut c X Y V := ⟨Q.high_ext x' h k.high, Q.low_ext v' k.low l, x⟩
  exact (w.iso cut.lower.some).trans (w v')

lemma Align.compareLow (h : Align P Q F χ ω K)
    {X Y : C.ac} {f : Mor X Y} {e} (gap : Gap P f e)
    {U V : D.ac} {g : Mor U V}
    (eq : Nonempty (F.obj (C.coneObj f.untri) ≅ D.coneObj g.untri)) :
    |χ (low P f) - ω (low Q g)| ≤ 3 * K * (K * e) := by
  let Z := C.coneObj f.untri
  let N := P.piece (1/8) (1/2) Z
  let M := P.piece (1/8) (7/8) Z
  have a : (1/8:ℝ) ≤ 1/2 := by norm_num
  have b : (1/2:ℝ) ≤ 7/8 := by norm_num
  have n : P.mass N ≤ e := (P.mass_iso (P.upper_lower _ _ Z).some.symm).trans_le gap.1
  have m : P.mass M ≤ 2 * e := (P.mass_split (P.cut_piece a b Z)).trans_le
    ((add_le_add gap.2 n).trans_eq (two_mul e).symm)

  have r : ω (low Q g) =
      ω (Q.lower (1/2) (F.obj M)) + ω (F.obj (P.lower (1/8) Z)) :=
    (h.charge.iso (Q.lower_iso _ eq.some.symm).some).trans (trim_low h.charge
      ((P.cut (7/8) Z).ext.map h.exact)
      ((P.cut_lower (a.trans b) Z).ext.map h.exact)
      (h.high (P.upper_high ..)) (h.mapsLow (P.lower_low ..)))
  have s : χ (low P f) = ω (F.obj N) + ω (F.obj (P.lower (1/8) Z)) :=
    (h.pull _).symm.trans (h.charge ((P.cut_lower a Z).ext.map h.exact))
  rw [r, s, add_sub_add_right_eq_sub]
  refine (abs_sub _ _).trans ((add_le_add (h.bound _) (h.bound _)).trans ?_)
  have h1 := (h.mass N).trans (mul_le_mul_of_nonneg_left n h.nonneg)
  have h2 := (Q.mass_lower_le (1/2) (F.obj M)).trans ((h.mass M).trans
    (mul_le_mul_of_nonneg_left m h.nonneg))
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 h.nonneg)
    (mul_le_mul_of_nonneg_left h2 h.nonneg)).trans_eq (by ring)


end

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {b b' c : Base S} {s s' t : Format}
variable {x : Station b s} {x' : Station b' s'} {y : Station c t}
variable {g : Session x y} {g' : Session x' y}

/-- Common partial availability (in terms of comparison on playback cones). -/
@[expose] def Shared (g : Session x y) (g' : Session x' y)
    (F : b.cat ⥤ b'.cat) : Prop :=
  ∀ n, ∃ u u', (g.pad n).Partial u (g.err n) ∧ (g'.pad n).Partial u' (g'.err n) ∧
    ∀ p : Program y.box, ∀ h : len S p.bat = 1,
      Nonempty (F.obj (b.cat.coneObj (u.play p h).untri) ≅
        b'.cat.coneObj (u'.play p h).untri)

/-- A common program in the unchanged station. -/
lemma common_chord {ψ : c.cat → ℝ} {L : ℝ} (h : g.Good) (h' : g'.Good)
    (e : @Eq (Bank S) g'.bank g.bank) (q : Quotes g.bank y ψ L) :
    ∃ p : Chord y, p.Valid g.swap ψ L ∧ p.Valid g'.swap ψ L := by
  obtain ⟨s,hs,h1⟩ := h.swap.reserve
  have a : ∃ s' : Set (Ask g.bank y.box), s'.Countable ∧
      ∀ p : Run y, p.Ready g.bank s' → ∀ n, (g'.pad n).swap.Tracks p (g'.err n) := by
    rw [← e]
    exact h'.swap.reserve
  obtain ⟨s',hs',h2⟩ := a
  obtain ⟨p,hp,hm,hq⟩ := q.chord _ (hs.union hs')

  refine ⟨p, ⟨h1 _ (fun a ha => hp a (Or.inl ha)), h1 _ (fun a ha => hm a (Or.inl ha)),
      q.1, hq⟩,
    ⟨h2 _ (fun a ha => hp a (Or.inr ha)), h2 _ (fun a ha => hm a (Or.inr ha)), q.1, hq⟩⟩

variable [TensorMeasured S] [QuantAPI]
variable {χ : b.cat → ℝ} {χ' : b'.cat → ℝ} {ψ : c.cat → ℝ}

theorem Session.Good.change {K K' L J : ℝ} (h : g.Good) (h' : g'.Good)
    (q : Quotes g.bank x χ K) (q' : Quotes g'.bank x' χ' K')
    (r : Quotes g.bank y ψ L) (bank : @Eq (Bank S) g'.bank g.bank)
    {F : b.cat ⥤ b'.cat} (align : Align x.price x'.price F χ χ' J)
    (share : Shared g g' F) :
    g.pair χ ψ = g'.pair χ' ψ := by
  obtain ⟨p,hp,hp'⟩ := common_chord h h' bank r
  choose u u' hu hu' sames using share
  have t1 := h.sample q hp _ hu
  have t2 := h'.sample q' hp' _ hu'
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (t1.sub t2) ?_
  obtain ⟨M,w⟩ := QuantAPI.bound s t
  have tv (v : Voice y) (hv : ∀ n, (g.pad n).swap.Tracks v.run (g.err n)) :
      Tendsto (fun n => χ (v.low x (u n)) - χ' (v.low x' (u' n))) atTop (𝓝 0) := by
    have z := ((h.zero.const_mul M).const_mul J).const_mul (3*J)
    simp only [mul_zero] at z
    refine squeeze_zero_norm (fun n => ?_) z
    exact align.compareLow
      ((w.2 h.left h.right).output _ _ v.sound (h.ok n).toDuplex (hv n) (hu n)).gap
      (sames n _ _)
  have t := ((tv _ hp.plus).sub (tv _ hp.minus)).const_mul L
  rw [sub_zero, mul_zero] at t
  refine t.congr (fun n => ?_)
  unfold Chord.sample
  ring


omit [TensorMeasured S] [QuantAPI] in
lemma Quotes.charge_bound {bank : Bank S} {K : ℝ} (q : Quotes bank x χ K) :
    IsCharge χ ∧ ∀ X, |χ X| ≤ (8*K) * x.price.mass X := by
  obtain ⟨h,a,d,ha,hd,eq⟩ := q
  obtain ⟨_,u,_⟩ := ha ∅ Set.countable_empty
  obtain ⟨_,v,_⟩ := hd ∅ Set.countable_empty
  constructor
  · intro _ _ _ e
    rw [eq,eq,eq,u.charge e,v.charge e]
    ring
  · intro X
    rw [eq,abs_mul,abs_of_nonneg h]
    exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (u.charge_bound X) (v.charge_bound X))) h).trans_eq (by ring)


omit [TensorMeasured S] [QuantAPI] in
lemma Quotes.align {new : Station b s'} {bank : Bank S} {K δ : ℝ}
    (q : Quotes bank new χ K)
    (h : x.price.Close new.price δ) (hd : δ ≤ 3 / 8) :
    Align x.price new.price (𝟭 (b.cat : Type)) χ χ (max (Real.exp δ) (8*K)) := by
  obtain ⟨c,k⟩ := q.charge_bound
  exact ⟨TriCat.exact_id _,
    fun a => new.price.high_mono (h.disp.high a) (by linarith),
    fun a => new.price.low_mono (h.disp.low a) (by linarith),
    fun _ => rfl, c,
    (Real.exp_pos δ).le.trans (le_max_left ..),
    fun X => (h.mass X).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (x.price.mass_nonneg _)),
    fun Y => (k Y).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (new.price.mass_nonneg _))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
