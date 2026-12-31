module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Snap.Deficit
public import OAI.NumberTheory.Langlands.Biscore.BiscorePair
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.Lovasz
import Mathlib.MeasureTheory.Group.Integral

/-!
# Tallying deficits over levels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
open MeasureTheory Set Filter

def Tally (R : ℝ) (f : ℝ → ℝ → ℝ) (price : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntegrableOn g (Ioc (-R) R) ∧
    (∫ s in Ioc (-R) R, g s) = price ∧
    ∀ s, IntegrableOn (f s) (Ioc (-R) R) ∧
      (∫ t in Ioc (-R) R, f s t) = g s

namespace Tally
variable {R : ℝ} {f g : ℝ → ℝ → ℝ} {x y : ℝ}

lemma mono (hf : Tally R f x) (hg : Tally R g y) (le : ∀ s t, f s t ≤ g s t) : x ≤ y := by
  obtain ⟨_,hx,rfl,h⟩ := hf
  obtain ⟨_,hy,rfl,k⟩ := hg
  apply integral_mono hx hy
  intro s; rw [← (h s).2, ← (k s).2]
  exact integral_mono (h s).1 (k s).1 (le s)

lemma add (hf : Tally R f x) (hg : Tally R g y) :
    Tally R (fun s t => f s t + g s t) (x+y) := by
  obtain ⟨a,hx,rfl,h⟩ := hf
  obtain ⟨b,hy,rfl,k⟩ := hg
  refine ⟨fun s => a s + b s,hx.add hy,integral_add hx hy,fun s =>
    ⟨(h s).1.add (k s).1,?_⟩⟩
  rw [integral_add (h s).1 (k s).1,(h s).2,(k s).2]

lemma scale (c : ℝ) (hf : Tally R f x) :
    Tally R (fun s t => c * f s t) (c*x) := by
  obtain ⟨a,hx,rfl,h⟩ := hf
  refine ⟨fun s => c * a s,hx.const_mul _,integral_const_mul ..,
    fun s => ⟨(h s).1.const_mul _,?_⟩⟩
  rw [integral_const_mul,(h s).2]

lemma sub (hf : Tally R f x) (hg : Tally R g y) :
    Tally R (fun s t => f s t - g s t) (x-y) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma right {e : ℝ → ℝ} (he : IntegrableOn e (Ioc (-R) R)) (hr : 0 ≤ R) :
    Tally R (fun s _ => e s) (2*R*∫ s in Ioc (-R) R, e s) := by
  refine ⟨fun s => 2*R*e s,he.const_mul _,integral_const_mul ..,fun s =>
    ⟨integrable_const _,?_⟩⟩
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,max_eq_left (by linarith)]
  ring

end Tally

open Score Topology
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

def snapshot (Y : Score L) (E : Biscore L) (s t : ℝ) : Snap L :=
  ⟨⊤,Y.ge s,fun b => cond b (E.neg.gt (-t)) (E.pos.ge t)⟩


theorem snapshot_good (Y : Score L) (E : Biscore L) (s t : ℝ) :
    (snapshot Y E s t).Good :=
  ⟨le_top, (E.isCompl t).inf_eq_bot,(E.isCompl t).sup_eq_top⟩

private theorem ae_ge_eq_gt (F : Score L) :
    ∀ᵐ t, F.ge t = F.gt t := by
  let := Ranked.metricSpace L
  have hc : ∀ᵐ t, ContinuousAt F.ge t := by
    rw [ae_iff]
    exact (rank_countable_discont F.ge_antitone).measure_zero volume
  filter_upwards [hc] with t ht
  exact tendsto_nhds_unique (ht.tendsto.mono_left nhdsWithin_le_nhds)
    (F.tendsto_ge_right t)


private theorem inner
    (Y : Score L) (E : Biscore L) (s : ℝ) (hp : E.pos.L1) (hn : E.neg.L1) :
    Integrable (fun t => (snapshot Y E s t).loss) ∧
      (∫ t, (snapshot Y E s t).loss) =
        -(E.pos.pair (.ind (Y.ge s)) + E.neg.pair (.ind (Y.ge s))) := by
  let : (volume : Measure ℝ).IsNegInvariant := by
    constructor
    change Measure.map Neg.neg (volume : Measure ℝ) = volume
    simpa using Real.smul_map_volume_mul_left (by simp : (-1 : ℝ) ≠ 0)
  let f (Z : Score L) (t : ℝ) :=
    rk (Y.ge s ⊓ Z.ge t) - if t ≤ 0 then rk (Y.ge s) else 0
  obtain ⟨pi,pp⟩ := pair_ind_by_layer hp (Y.ge s)
  obtain ⟨ni,np⟩ := pair_ind_by_layer hn (Y.ge s)
  change Integrable (f E.pos) at pi
  change Integrable (f E.neg) at ni
  change _ = ∫ t, f E.pos t at pp
  change _ = ∫ t, f E.neg t at np
  rw [← integral_neg_eq_self] at np
  have h : ∀ᵐ t, -(f E.pos t + f E.neg (-t)) = (snapshot Y E s t).loss := by
    have ht : ∀ᵐ t, E.neg.ge (-t) = E.neg.gt (-t) :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        (ae_ge_eq_gt E.neg)
    filter_upwards [ht,show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t he hne
    change -(_ + _) = rk (Y.ge s) - rk (Y.ge s ⊓ E.pos.ge t) -
        rk (Y.ge s ⊓ E.neg.gt (-t))
    unfold f
    simp only [he, neg_nonpos]
    rcases lt_or_gt_of_ne hne with h|h
    · rw [ite_eq_left h.le, ite_eq_right h.not_ge]; ring
    · rw [ite_eq_right h.not_ge, ite_eq_left h.le]; ring
  refine ⟨((pi.add ni.comp_neg).neg).congr h, ?_⟩
  rw [pp,np,← integral_add pi ni.comp_neg,← integral_neg]
  exact integral_congr_ae (h.mono fun _ h => h.symm)

omit [Ranked L] [CutOK L] in
private theorem edge {Z : Score L} {R u} (hr : Z.InRange (-R) R) (hu : u ∉ Ioc (-R) R) :
    Z.ge u = ⊤ ∨ Z.ge u = ⊥ := by
  by_cases h : u ≤ -R
  · left
    exact top_unique (by simpa [h] using hr.1 u)
  right
  exact bot_unique (by simpa [show ¬ u ≤ R from fun h' => hu ⟨lt_of_not_ge h,h'⟩] using hr.2 u)

theorem tally_price {Y : Score L} {E : Biscore L} {R}
    (hy : Y.InRange (-R) R)
    (hp : E.pos.InRange (-R) R) (hn : E.neg.InRange (-R) R) :
    Tally R (fun s t => (snapshot Y E s t).loss) (-(E.pos.pair Y + E.neg.pair Y)) := by
  have p : E.pos.Bounded := ⟨_,_,hp⟩
  have n : E.neg.Bounded := ⟨_,_,hn⟩
  have y : Y.Bounded := ⟨_,_,hy⟩
  have m : E.pos.mean + E.neg.mean = 0 := by
    rw [← mean_add p.l2.l1 n.l2.l1,E.opp,mean_zero]
  obtain ⟨pi,pp⟩ := p.l2.pair_by_layer y.l2
  obtain ⟨ni,np⟩ := n.l2.pair_by_layer y.l2
  let g s := -(E.pos.pairLayer Y s + E.neg.pairLayer Y s)
  have he (s) : g s = -(E.pos.pair (.ind (Y.ge s)) + E.neg.pair (.ind (Y.ge s))) := by
    simp [g,pairLayer,sub_add_sub_comm,ite_add_ite,m]
  refine ⟨g, (pi.add ni).neg.integrableOn, ?_, fun s => ?_⟩
  · rw [pp,np,← integral_add pi ni,← integral_neg]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    rw [he]
    rcases edge hy hs with h | h <;> simp [h,m]
  obtain ⟨ii,i⟩ := inner Y E s p.l2.l1 n.l2.l1
  refine ⟨ii.integrableOn, ?_⟩
  rw [he,← i]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have q := E.isCompl t
  change rk (Y.ge s) - rk (Y.ge s ⊓ E.pos.ge t) - rk (Y.ge s ⊓ E.neg.gt (-t)) = 0
  rcases edge hp ht with h | h
  · have h' := q.inf_eq_bot
    rw [h, top_inf_eq] at h'
    simp [h,h']
  · have h' := q.sup_eq_top
    rw [h, bot_sup_eq] at h'
    simp [h,h']

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
