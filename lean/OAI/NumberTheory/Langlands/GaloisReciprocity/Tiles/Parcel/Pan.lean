module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutGeometry
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BalanceOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Bound on positive pan mass

For a short pair of equal-width low/high bands assign to each
positive-area lens its full nominal weight (irrespective of
partial overlap); these weights still have bounded sum. Compare
the actual pooled weights for twice-wider windows. This lets us
work with scaled contractions on both sides for sending pressure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real


namespace Pan

open Analysis.Langlands

section

variable (L : Mill) (b c : Band)

/-- Actual area. -/
def area (p : Nat.Primes) :=
  (shot .low p).area (b.shape L.D .low) (c.shape L.D .high)

/-- Full nominal area. -/
def den (p : Nat.Primes) :=
  Band.singleDen L.D (shot .low p) b c

/-- Full nominal weight for positive lenses only. -/
def coef (p : Nat.Primes) :=
  if 0 < area L b c p then den L b c p / (b.m * c.m) else 0

variable {L b c}

lemma den_pos (L : Mill) (hb : b.Good) (hc : c.Good) (p : Nat.Primes) :
    0 < den L b c p :=
  div_pos (mul_pos (mul_pos (mul_pos L.D.pos hb.mp) hc.mp) (omega_pos _)) hc.wp

lemma coef_nonneg (L : Mill) (hb : b.Good) (hc : c.Good) (p : Nat.Primes) :
    0 ≤ coef L b c p :=
  ite_nonneg (div_nonneg (den_pos L hb hc p).le (mul_pos hb.mp hc.mp).le) le_rfl

lemma coef_le (L : Mill) (hb : b.Good) (hc : c.Good) (p : Nat.Primes) :
    coef L b c p ≤ L.D.factor * pMass p / c.w := by
  unfold coef
  split
  · rw [den, Band.singleDen, omega_shot, pMass]
    apply le_of_eq
    have := hb.mp; have := hc.mp
    field_simp
  · exact (div_pos (mul_pos L.D.pos (pMass_pos _)) hc.wp).le

lemma split (h : L.Works) (hw : b.w = c.w)
    {p : Nat.Primes} (hp : 0 < area L b c p) :
    L.K.frob p ∈ L.D.H ∧ |Band.gap .low b c - log p.val| ≤ b.w := by
  obtain ⟨x,y,hx,hy,⟨k,ek⟩⟩ := h.law.witness _ _ _ hp
  subst y
  obtain ⟨⟨xb,xe⟩,xx⟩ := Band.mem_support hx
  obtain ⟨⟨yb,ye⟩,yy⟩ := Band.mem_support hy
  simp only [shot, Sky.disp, pow_one, Prod.fst_mul,
    Set.mem_preimage, Prod.snd_mul, toAdd_mul, toAdd_ofAdd] at yb ye yy
  constructor
  · have hm := L.D.H.mul_mem (L.D.H.inv_mem xx) yy
    rw [inv_mul_cancel_left] at hm
    simpa [mul_assoc] using L.D.normal.conj_mem _ hm k⁻¹
  · unfold Band.gap
    rw [abs_le]
    constructor <;> linarith

private def wider (b : Band) := { b with w := 2*b.w }

private lemma wider_good (hb : b.Good) (hs : b.w ≤ 1/20) :
    (wider b).Good :=
  ⟨mul_pos (by norm_num) hb.wp, by dsimp only [wider]; linarith, hb.mp⟩

private lemma coef_wider (h : L.Works)
    (hb : b.Good) (hc : c.Good) (hw : b.w = c.w) (hs : b.w ≤ 1/20)
    {p : Nat.Primes} (good : L.K.good p) :
    coef L b c p ≤ 4 * weight L .low (wider b) (wider c) p := by
  have fb := wider_good hb hs
  have fc := wider_good hc (hw ▸ hs)
  unfold coef
  split
  next hp =>
    obtain ⟨active,err⟩ := split h hw hp
    have q := (h.law.matched .low fb fc (d := shot .low p)
      ⟨good, Nat.one_pos⟩ rfl (by simpa [shot]) (congrArg (2*·) hw)).total
    rw [delay_shot, Fintype.sum_unique] at q
    have e : |Band.gap .low b c - log p.val| / (wider b).w ≤ (1/2:ℝ) := by
      rw [div_le_iff₀ fb.wp]
      dsimp only [wider]
      linarith
    have d := (le_div_iff₀ (den_pos L fb fc p)).mp ((sub_le_sub_left e 1).trans q)
    have den2 : den L b c p = 2 * den L (wider b) (wider c) p := by
      simp only [den, Band.singleDen, wider]
      field_simp
    rw [den2, weight, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hb.mp hc.mp).le
  · exact mul_nonneg (by norm_num) (weight_nonneg _ _ fb fc _)

private lemma coef_sum (h : L.Works)
    (hb : b.Good) (hc : c.Good) (hw : b.w = c.w) (hs : b.w ≤ 1/20)
    {P : Finset Nat.Primes} (cover : Covers L.K P (Band.gap .low b c))
    (g : L.threshold ≤ Band.gap .low b c) :
    (∑ p ∈ P, coef L b c p) ≤ 4 + poolErr .low b c := by
  have fb := wider_good hb hs
  have fc := wider_good hc (hw ▸ hs)
  refine (Finset.sum_le_sum fun p hp => coef_wider h hb hc hw hs (cover.good p hp)).trans ?_
  have tot := (abs_le.mp (pool_kit L h .low _ rfl fb fc P g cover).total).2
  have err : poolErr .low b c = 4 * poolErr .low (wider b) (wider c) := by
    simp only [poolErr, Band.gap, wider]
    field_simp
    ring
  rw [← Finset.mul_sum, err, ← Finset.sum_attach]
  change (∑ p ∈ P.attach, weight L .low (wider b) (wider c) p) - 1 ≤ _ at tot
  linarith

def mass (P : Finset Nat.Primes) := ∑ p ∈ P, pMass p

lemma mass_nonneg (P : Finset Nat.Primes) : 0 ≤ mass P :=
  Finset.sum_nonneg fun _ _ => (pMass_pos _).le

lemma mass_mono {P Q : Finset Nat.Primes} (h : P ⊆ Q) : mass P ≤ mass Q :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (pMass_pos _).le

private lemma coef_mass (L : Mill) (hb : b.Good) (hc : c.Good)
    (P : Finset Nat.Primes) :
    (∑ p ∈ P, coef L b c p) ≤ 2 * c.w⁻¹ * mass P := by
  refine (Finset.sum_le_sum (s := P) fun p _ => coef_le L hb hc p).trans ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, ← mass, div_eq_mul_inv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L.D.le
    (inv_nonneg.mpr hc.wp.le)) (mass_nonneg _)

open Finset

lemma mass_union (P Q : Finset Nat.Primes) : mass (P ∪ Q) ≤ mass P + mass Q :=
  (le_add_of_nonneg_right (mass_nonneg (P ∩ Q))).trans_eq (sum_union_inter ..)

lemma mass_biUnion {ι : Type*} (s : Finset ι) (f : ι → Finset Nat.Primes) :
    mass (s.biUnion f) ≤ ∑ i ∈ s, mass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert i s h ih =>
    rw [biUnion_insert, sum_insert h]
    exact (mass_union ..).trans (add_le_add le_rfl ih)

end

open Logic.Langlands.Pulse

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {b c : ∀ [Tick], Band}
  {P : ∀ [Tick], Finset Nat.Primes}

lemma coef_mod (h : Often L.Works) (hb : Bench L .low b) (hc : Bench L .high c)
    (hw : Often (b.w = c.w ∧ b.w ≤ 1/20)) (hf : Fast L .low .high b c P) :
    Moderate base (glim (∑ p ∈ P, coef L b c p)) := by
  have err := (credit.subpower.moderate.trans between.subpower.moderate).of_negligible
    (hf.err hb hc)
  refine ((limited_std 4).moderate.add err.moderate).of_abs_le ?_
  pulse [h,hb.good,hc.good,hw,hf.covers,hf.threshold] with h hb hc hw hcvr ht
  rw [abs_of_nonneg (Finset.sum_nonneg fun p _ => coef_nonneg L hb hc p)]
  exact (coef_sum h hb hc hw.1 hw.2 hcvr ht).trans (le_abs_self _)

/-- Negligible-prime set even for the culling procedure. -/
def Null (P : ∀ [Tick], Finset Nat.Primes) : Prop :=
  Negligible fuel (glim (mass P))

lemma Null.coef_negligible (n : Null P)
    (hb : Bench L .low b) (hc : Bench L .high c) :
    Negligible base (glim (∑ p ∈ P, coef L b c p)) := by
  apply (credit.subpower.moderate.trans between.subpower.moderate).of_negligible
  refine (((limited_std 2).moderate.mul (credit.subpower.moderate.trans hc.width)).mul_negligible
    n).mono (leO_of_abs_le ?_)
  pulse [hb.good,hc.good] with hb hc
  rw [abs_of_nonneg (Finset.sum_nonneg fun p _ => coef_nonneg L hb hc p)]
  exact (coef_mass L hb hc P).trans (le_abs_self _)

open Finset

lemma Null.sub {Q : ∀ [Tick], Finset Nat.Primes} (n : Null P) (h : Often (Q ⊆ P)) :
    Null Q := by
  unfold Null at *
  apply n.mono (leO_of_abs_le ?_)
  pulse [h] with h
  rw [abs_of_nonneg (mass_nonneg Q), abs_of_nonneg (mass_nonneg P)]
  exact mass_mono h

lemma Null.union {Q : ∀ [Tick], Finset Nat.Primes} (p : Null P) (q : Null Q) :
    Null (P ∪ Q) := by
  unfold Null at *
  apply (p.add q).mono (leO_of_abs_le ?_)
  pulse
  rw [abs_of_nonneg (mass_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  exact mass_union P Q

lemma Null.diff {Q : ∀ [Tick], Finset Nat.Primes} (p : Null P) (q : ¬Null Q) :
    ¬Null (Q \ P) := by
  intro h
  apply q
  refine (h.union p).sub ?_
  pulse
  intro x hx
  by_cases e : x ∈ P
  · exact mem_union_right _ e
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)

lemma null_empty : Null ∅ := by simp [Null,mass, glim_zero, negligible_zero]

lemma nonempty (p : ¬Null P) : Often P.Nonempty := by
  by_contra h
  refine p (null_empty.sub ?_)
  pulse [often_not.mpr h] with h
  exact (not_nonempty_iff_eq_empty.mp h).le

lemma pick (p : ¬Null P) : ∃ x : ∀ [Tick], Nat.Primes, Often (x ∈ P) :=
  Often.choose (nonempty p)

lemma null_biUnion {ι : ∀ [Tick], Type*} [∀ [Tick], Fintype ι] [∀ [Tick], Nonempty ι]
    (h : Moderate fuel (glim (fun [Tick] => (Fintype.card ι : ℝ))))
    {f : ∀ [Tick], ι → Finset Nat.Primes}
    (n : ∀ i : ∀ [Tick], ι, Null (f i)) :
    Null (univ.biUnion f) := by
  obtain ⟨i,hi⟩ : ∃ i : ∀ [Tick], ι, Often (∀ j, mass (f j) ≤ mass (f i)) := by
    apply Often.choose (p := fun i => ∀ j, mass (f j) ≤ mass (f i))
    pulse
    obtain ⟨i,-,hi⟩ := exists_max_image univ (mass ∘ f) univ_nonempty
    exact ⟨i, fun j => hi _ (mem_univ _)⟩
  apply (h.mul_negligible (n i)).mono (leO_of_abs_le ?_)
  pulse [hi] with hi
  rw [abs_of_nonneg (mass_nonneg _)]
  refine (mass_biUnion _ _).trans (le_trans ?_ (le_abs_self _))
  simpa using sum_le_sum (s := univ) fun j _ => hi j

end Pan

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
