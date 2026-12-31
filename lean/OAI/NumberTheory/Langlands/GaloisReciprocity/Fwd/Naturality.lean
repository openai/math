module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Payment
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Projects
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pack
import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Optics across widths

Information agrees on common slot intervals, so optimizers are natural
for projections within these slots. In particular a tuple of such
optimizers is preserved by projection.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open scoped Ac

namespace Delta.Gain

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {A B : C}

theorem push_opt {f : Sb A → ℝ} {g : Sb B → ℝ} (hf : Gain f) (hg : Gain g)
    {p : Mor A B} {I J} (hij : I ≤ J) (hp : p.MonicOn J)
    (he : ∀ x ≤ J, f x = g (p.push x)) (r : ℝ) :
    p.push (opt f I J r) = opt g (p.push I) (p.push J) r := by
  let u := opt f I J r
  have hu : u ∈ Icc I J := hf.opt_mem hij r
  have hw := hg.opt_mem (p.push_mono hij) r
  obtain ⟨v,hv,eq⟩ := p.lift_sub hw.2
  have lv : I ≤ v := (hp.push_le_push hij hv).mp (eq.symm ▸ hw.1)
  have enet (x) (hx : x ≤ J) : net f r x = net g r (p.push x) := by
    rw [net, net, he x hx, (hp.mono hx).rk_push]
  have ku : p.push u ∈ Icc (p.push I) (p.push J) := ⟨p.push_mono hu.1, p.push_mono hu.2⟩
  refine le_antisymm (hg.le_opt ku ?_) (eq ▸ p.push_mono (hf.le_opt ⟨lv,hv⟩ ?_))
  · rw [← eq, ← enet _ hv, ← enet _ hu.2]
    exact hf.net_le_opt ⟨lv,hv⟩ r
  · rw [enet _ hu.2, enet _ hv, eq]
    exact hg.net_le_opt ku r

end Delta.Gain

open ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

namespace SlotTape

open Langlands

theorem Optic.family {I} (hi : t.Optic I) (v : t.Valid P U σ)
    {s} (hs : Family t.width s) (hm : ∑ B ∈ s, B.mass = t.width) :
    (s.sup fun B => I ⊓ t.slot B) = I := by
  have ht : s.SupIndep (fun B => I ⊓ t.slot B) := (v.indep hs).mono fun _ _ => inf_le_right
  refine eq_of_le_of_rk_ge (Finset.sup_le fun _ _ => inf_le_left) ?_
  rw [ht.rk_sup (Sb.rk_bot _), Finset.sum_congr rfl
    (fun _ hb => hi.split.density v.toValid (hs.fit hb)), ← Finset.sum_mul, hm,
    mul_div_cancel₀ _ v.width_pos.ne']

theorem Optic.le_of_small {I} (hi : t.Optic I) (v : t.Valid P U σ)
    {d} (hd : 0 < d) {J}
    (h : ∀ B : Box L, B.mass < d → I ⊓ t.slot B ≤ J) :
    I ≤ J := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t.width / d)
  have hp : 0 < (n : ℝ) := (div_pos v.width_pos hd).trans hn
  obtain ⟨B,hb⟩ := exists_box v.bw (div_pos v.width_pos hp)
  have he : n * B.mass = t.width := hb ▸ mul_div_cancel₀ _ hp.ne'
  obtain ⟨s,hs,_,hm,ha⟩ := pack B he.le

  rw [← hi.family v hs (hm.trans he)]
  refine Finset.sup_le fun B' hb' => h B' ?_
  obtain ⟨x,rfl⟩ := ha B' hb'
  rw [mass_shift, hb]
  exact (div_lt_iff₀' hp).mpr ((div_lt_iff₀ hd).mp hn)

/-- Compatibility on slots, as a condition on two optics. -/
def Agrees (t t' : SlotTape R L X) (f : Mor t.base.gen t'.base.gen)
    (I : t.base.Cut) (I' : t'.base.Cut) : Prop :=
  ∀ {B : Box L}, B.mass < t'.width →
    f.push (I ⊓ t.slot B) = I' ⊓ t'.slot B

variable {t' : SlotTape R L X} {f : Mor t.base.gen t'.base.gen}
    {I J : t.base.Cut} {I' J' : t'.base.Cut}

theorem agrees_bot : t.Agrees t' f ⊥ ⊥ := by intro B _; simp

theorem Projects.agrees_top (h : t.Projects t' f) : t.Agrees t' f ⊤ ⊤ := by
  intro B hb
  rw [top_inf_eq, top_inf_eq, h.push hb.le]

theorem Agrees.push (h : t.Agrees t' f I I') (v : t.Valid P U σ) (v' : t'.Valid P U σ)
    (hi : t.Optic I) (hi' : t'.Optic I') :
    f.push I = I' := by
  apply le_antisymm
  · apply Mor.push_le_iff.mpr
    refine hi.le_of_small v v'.width_pos fun B hb => Mor.push_le_iff.mp ?_
    rw [h hb]; exact inf_le_left
  · refine hi'.le_of_small v' v'.width_pos fun B hb => ?_
    rw [← h hb]; exact f.push_mono inf_le_left

namespace Projects

variable (h : t.Projects t' f)
include h

theorem push_inf_cell (v : t.Valid P U σ) (v' : t'.Valid P U σ)
    (hi : t.Agrees t' f I I') (hb : B.mass < t'.width) (s) :
    f.push (I ⊓ (t.mark B).cell s) = I' ⊓ (t'.mark B).cell s := by
  have le := v.cell_le (hb.trans_le h.width_le) s
  rw [← inf_eq_right.mpr le, ← inf_assoc,
    (h.monicOn v.toValid v'.toValid hb.le).push_inf inf_le_right le,
    hi hb, h.push_cell hb, inf_assoc, inf_eq_right.mpr (v'.cell_le hb s)]

variable [LengthComplete R.G]
    (th : q.Theory P U) (v : t.Informed q P U σ) (v' : t'.Informed q P U σ)
include th v v'

theorem info_push {s} (hs : MeasurableSet s) (hb : B.mass < t'.width)
    {V} (hv : V ≤ t.slot B) :
    t.info q s V = t'.info q s (f.push V) := by
  refine th.projects v.neutral v'.neutral h.integral (h.epic v'.toValid) ?_
    (h.monicOn v.toValid v'.toValid hb.le).rk_push ?_ hv
  · filter_upwards [v'.fit] with i hi
    exact h.push_cell hi s
  · rw [h.push hb.le]
    change t.info .. = t'.info ..
    rw [v.info_slot hs (hb.trans_le h.width_le), v'.info_slot hs hb, h.mult_eq]

theorem opt_agrees {s} (hs : MeasurableSet s)
    (hi : t.Optic I) (hj : t.Optic J) (hij : I ≤ J)
    (hi' : t'.Optic I') (hj' : t'.Optic J') (hij' : I' ≤ J')
    (ai : t.Agrees t' f I I') (aj : t.Agrees t' f J J') (r : ℝ) :
    t.Agrees t' f (Delta.opt (t.info q s) I J r) (Delta.opt (t'.info q s) I' J' r) := by
  intro B hb
  rw [(v.optical hs).opt_slot v.valid hi hj hij _ (hb.trans_le h.width_le),
    (v'.optical hs).opt_slot v'.valid hi' hj' hij' _ hb, ← ai hb, ← aj hb]
  exact (v.gain s).push_opt (v'.gain s) (inf_le_inf_right _ hij)
    ((h.monicOn v.toValid v'.toValid hb.le).mono inf_le_right)
    (fun _ hle => h.info_push th v v' hs hb (hle.trans inf_le_right)) _

theorem info_density_eq (hi : t.Optic I) (hi' : t'.Optic I')
    (ai : t.Agrees t' f I I') {s} (hs : MeasurableSet s) :
    t.info q s I / t.width = t'.info q s I' / t'.width := by
  obtain ⟨B,hb⟩ := exists_small v'.bw v'.width_pos
  apply mul_left_cancel₀ B.mass_pos.ne'
  rw [← v.info_optic_slot hi (hb.trans_le h.width_le) hs,
    ← v'.info_optic_slot hi' hb hs, ← ai hb]
  exact h.info_push th v v' hs hb inf_le_right

end Projects
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
