module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stops
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Budgeting the stops

Low to high reel, low to return reel, and to respective opposite
extra: the two key ratios for comparison backwards and forwards.
And at the fourth corner a high reel serving as a return reel.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stops

open Analysis.Langlands

open Logic.Langlands.Pulse Real

variable [Scope] [Clock]

structure Loaded (o : ∀ [Tick], Stops) : Prop where
  valid : Often o.Valid
  tall : Negligible fuel (glim o.P⁻¹)

/-- The two ratios, in low-high order. -/
structure Reach (b c : ∀ [Tick], Band) : Prop where
  left : Negligible fuel (glim (b.other .low / c.m))
  right : Negligible fuel (glim (c.other .high / b.m))

namespace Loaded

variable {o : ∀ [Tick], Stops}

private lemma reach (h : Loaded o) {b c : ∀ [Tick], Band} (i j : ℤ)
    (data : Often (o.Valid → b.Good ∧ c.Good ∧ b.other .low = o.P^i ∧ c.m = o.P^j))
    (lt : i < j) (len : j-i ≤ 4) (gap : Often (o.P^5 ≤ exp (c.t-b.t))) :
    Reach b c := by
  constructor <;> refine h.tall.mono (leO_of_abs_le ?_) <;>
    pulse [h.valid,data,gap] with ho hd hg <;>
    obtain ⟨hb,hc,hl,hr⟩ := hd ho
  · simpa [abs_of_pos (div_pos (hb.other_pos .low) hc.mp)] using
      ((ho.ratios hl hr lt len hg).1.trans (le_abs_self _))
  · simpa [abs_of_pos (div_pos (hc.other_pos .high) hb.mp)] using
      ((ho.ratios hl hr lt len hg).2.trans (le_abs_self _))

variable {a b z : ∀ [Tick], ℝ}

theorem across (h : Loaded o) (g : Often (o.P^5 ≤ exp (b - a))) :
    Reach (o.low a) (o.high b) := by
  refine h.reach (-2) 2 ?_ (by decide) (by decide) g
  pulse
  exact fun ho => ⟨ho.low _, ho.high _, o.low_other _, rfl⟩

theorem behind (h : Loaded o) (g : Often (o.P^5 ≤ exp (1 - a))) :
    Reach (o.low a) o.shim := by
  refine h.reach (-2) (-1) ?_ (by decide) (by decide) g
  pulse
  exact fun ho => ⟨ho.low _, ho.shim, o.low_other _, (zpow_neg_one o.P).symm⟩

theorem ahead (h : Loaded o) (g : Often (o.P^5 ≤ exp (0 - a))) :
    Reach (o.low a) o.right := by
  refine h.reach (-2) 0 ?_ (by decide) (by decide) g
  pulse
  exact fun ho => ⟨ho.low _, o.right_good, o.low_other _, (zpow_zero o.P).symm⟩

theorem back (h : Loaded o) (g : Often (o.P^5 ≤ exp (b - -z))) :
    Reach (o.left z) (o.high b) := by
  refine h.reach 1 2 ?_ (by decide) (by decide) g
  pulse
  exact fun ho => ⟨ho.left _, ho.high _, o.left_other _, rfl⟩

variable {J : Type} [Fintype J] [Nonempty J]

private lemma tank [Tick] {A : Alphabet} {D : Drum A} {L : Mill} (C : Climate L.S)
    {S : Reel L D .high J} {o : Stops} (ho : o.Valid) (hs : S.band = o.shim) :
    |(S.recipe C).tank o.right| ≤ 4 := by
  have gm := hs.symm ▸ ho.shim
  have one : S.band.m ≤ 1 := by rw [hs]; exact inv_le_one_of_one_le₀ ho.size
  have f (i : Row) : |(S.band.cell i).other .high| ≤ 1 := by
    have : 0 ≤ (S.band.cell i).t :=
      le_trans (by rw [hs]; exact zero_le_one : 0 ≤ S.band.t) (gm.within i).left
    rw [abs_of_pos ((gm.cell i).other_pos _)]
    exact (mul_le_of_le_one_left gm.mp.le (exp_le_one_iff.mpr (neg_nonpos.mpr this))).trans one
  have crest : |(S.recipe C).crest| ≤ 1 := by
    let x i := (S.band.cell i).other .high
    obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    change |Finset.univ.sup' Finset.univ_nonempty x| ≤ 1
    rw [eq]; exact f i
  have : o.right.other .high = 1 := by simp [Band.other, Stops.right]
  change |(1 + S.band.m) * (o.right.other .high + (S.recipe C).crest)| ≤ 4
  rw [this,abs_mul]
  refine (mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2) : _ ≤ (2:ℝ) * 2).trans (by norm_num)
  · rw [abs_of_pos (add_pos one_pos gm.mp)]; linarith only [one]
  · rw [abs_le] at crest ⊢
    constructor <;> linarith only [crest]

theorem seatback {L : ∀ [Tick], Mill} (C : ∀ [Tick], Climate L.S)
    {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
    {S : ∀ [Tick], Reel L D .high J} (h : Loaded o) (s : Often (S.band = o.shim))
    (hz : Often (0 ≤ z)) {d : ∀ [Tick], Shot} (lo : Often (d.start = .low))
    (v : Often (d.Valid L.K)) (mem : Often ((L.K.frob d.p)^d.j ∈ L.D.H))
    (eq : Often (z = delay d)) :
    Seatback C S (o.left z) o.right d where
  start := lo
  valid := v
  district := mem
  eqw := by pulse; rfl
  delay := by pulse [eq] with e; simpa [Band.gap, Stops.left, Stops.right] using e
  left := by pulse [s,hz] with e p; rw [e]; exact o.apart_left p
  right := by pulse [s] with e; rw [e]; exact o.apart_right
  small := by
    refine ((credit.moderate.trans moderate_groups).mul_negligible h.tall).mono (leO_of_abs_le ?_)
    pulse [s] with hs
    change |(Fintype.card Groups : ℝ) * S.band.m / 1| ≤ _
    rw [hs,div_one]
    exact le_rfl
  budget := by
    refine ((limited_std 4).moderate.mul_negligible h.tall).mono (leO_of_abs_le ?_)
    pulse [h.valid,s,eq] with ho hs he
    have p := zero_lt_one.trans_le ho.size
    have den := ho.den L.D d he
    rw [abs_div, abs_of_pos (p.trans_le den)]
    apply le_trans (div_le_div₀ (by norm_num) (tank C ho hs) p den)
    rw [div_eq_mul_inv]
    exact le_abs_self _

end Loaded

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stops
