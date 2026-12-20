module

public import OAI.NumberTheory.ShaFiniteness.Flags.DialIndep
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsMirror
public import OAI.NumberTheory.ShaFiniteness.Flags.Convex
import OAI.NumberTheory.ShaFiniteness.Flags.ScoreOrder

/-!
# Chamber levels

They have complements among chamber levels on the same block. Also a
rounded chamber has an opposite using these levels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Filter

variable {X : Type*} [Flags X] {x y : X}

lemma isCompl_cut (h : cadd x y = 0) {t : ℝ} (ht : displ 0 x {t} = 0) :
    IsCompl (cut x t) (cut y (-t)) := by
  obtain ⟨S,hs,hx,hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,m⟩ := hs.scores
  have ne : ∀ᵐ w ∂μ, w x ≠ t := by
    rw [ae_iff]; simp_rw [not_ne_iff]
    change μ ((fun w => w x) ⁻¹' {t}) = 0
    rw [← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton t), m.map_eval hx]
    simpa
  have a := hs.cut_mem hx t
  have b := hs.cut_mem hy (-t)
  have e : ∀ᵐ w ∂μ, w x + w y = 0 := by
    filter_upwards [m.ae_cadd hx hy, m.ae_zero] with w e z
    rwa [h, z, eq_comm] at e
  have r : ∀ᵐ w ∂μ, (w ∈ seen (cut x t) ↔ w ∉ seen (cut y (-t))) := by
    filter_upwards [m.seen_cut hx t, m.seen_cut hy (-t), e, ne] with w s u e ne
    refine (Iff.of_eq s).trans (Iff.trans ?_ (not_congr (Iff.of_eq u)).symm)
    rw [not_le]; constructor <;> intro <;> rcases ne.lt_or_gt with h|h <;> linarith
  refine IsCompl.of_eq (bot_unique ?_) (top_unique ?_)
  · apply (m.seen_le_iff hs (hs.patch.inf_mem a b) hs.patch.bot_mem).mp
    refine (m.seen_inf a b).le.trans ?_
    exact r.mono fun _ rw h => (rw.mp h.1 h.2).elim
  · apply (m.seen_le_iff hs hs.patch.top_mem (hs.patch.sup_mem a b)).mp
    refine EventuallyLE.trans ?_ (m.seen_sup a b).ge
    exact r.mono fun _ rw _ => (or_iff_not_imp_right).mpr rw.mpr

variable {I J : Set ℕ}

def Chamber.back (c : Chamber) : Chamber := ⟨c.gate, -c.vec⟩

lemma Chamber.On.back {c : Chamber} (hc : c.On I) : c.back.On I :=
  ⟨hc.gate, by simpa [Chamber.back] using hc.support⟩

namespace Meter

variable (m : Meter X)

lemma cadd_back (c : Chamber) : cadd (m.eval c) (m.eval c.back) = 0 := by
  simp only [eval, Chamber.back, act, ← gateAct_cadd, ← dial_add, add_neg_cancel, m.dial_zero,
    gateAct_zero]

def Level (I : Set ℕ) (u : Obj X) : Prop := ∃ x, m.Ch I x ∧ ∃ t, cut x t = u

lemma level_bot : m.Level I ⊥ := ⟨_,m.ch_zero I,1,by simp [cut_zero]⟩

lemma level_top : m.Level I ⊤ := ⟨_,m.ch_zero I,0,by simp [cut_zero]⟩

variable {m} {u v : Obj X}

lemma Ch.level (hx : m.Ch I x) (t) : m.Level I (cut x t) := ⟨_,hx,t,rfl⟩

lemma Level.mono (hu : m.Level I u) (h : I ⊆ J) : m.Level J u :=
  let ⟨_, hx, t, e⟩ := hu; ⟨_, hx.mono h, t, e⟩

lemma Level.len_inf (hu : m.Level I u) (hv : m.Level J v)
    (hr : rate X = 1) (d : Disjoint I J) : len (u ⊓ v) = len u * len v := by
  obtain ⟨_,hx,s,rfl⟩ := hu
  obtain ⟨_,hy,t,rfl⟩ := hv
  exact hx.len_inf hy hr d s t

lemma Ch.exists_opp (hx : m.Ch I x) : ∃ y, m.Ch I y ∧ OAI.NumberTheory.HeckeWeil.AR.cadd x y = 0 := by
  obtain ⟨c,hc,rfl⟩ := hx
  exact ⟨_, m.ch_eval hc.back, m.cadd_back c⟩

lemma Ch.displ_singleton (hx : m.Ch I x) (hne : x ≠ 0) (t : ℝ) :
    displ 0 x {t} = 0 := by
  obtain ⟨c,_,rfl⟩ := hx
  have h : (varianceBits c.vec).toNNReal ≠ 0 := by
    intro h
    have e : varianceBits c.vec = 0 := by
      rw [← Real.coe_toNNReal _ (varianceBits_nonneg _), h]; norm_cast
    exact hne (size_eq_zero.mp (sq_eq_zero_iff.mp (by rw [size_eval_sq, e, mul_zero])))
  have := nullSingletonClass_gaussianReal (μ := 0) h
  rw [law_eval]
  simp

lemma Ch.complements (hx : m.Ch I x) :
    ∃ f : ℝ → Obj X, Monotone f ∧ (∀ t, m.Level I (f t)) ∧ ∀ t, IsCompl (cut x t) (f t) := by
  by_cases hn : x = 0
  · subst x
    refine ⟨fun t => if t ≤ 0 then ⊥ else ⊤, ?_, fun t => ?_, fun t => ?_⟩
    · intro s t h; dsimp only; split_ifs <;> simp; linarith
    · dsimp only; split
      · exact m.level_bot
      · exact m.level_top
    · rw [cut_zero]; dsimp only; split <;> exact IsCompl.of_eq (by simp) (by simp)
  obtain ⟨y,hy,e⟩ := hx.exists_opp
  exact ⟨_, fun _ _ h => antitone_cut y (neg_le_neg h), fun _ => hy.level _,
    fun _ => isCompl_cut e (hx.displ_singleton hn _)⟩

lemma Level.exists_compl (hu : m.Level I u) : ∃ v, m.Level I v ∧ IsCompl u v := by
  obtain ⟨_,hx,t,rfl⟩ := hu
  obtain ⟨_,_,l,c⟩ := hx.complements
  exact ⟨_,l t,c t⟩

lemma Ch.level_round (hx : m.Ch I x) (g : Levels) :
    SimpleOn {u | m.Level I u} (g.round x) := by
  have p := g.supports_round x
  exact ⟨p.simple,p.cases_cut m.level_top m.level_bot
    (fun _ => by rw [g.cut_round]; exact hx.level _)⟩

lemma Ch.opp_round (hx : m.Ch I x) (g : Levels) :
    ∃ y, SimpleOn {u | m.Level I u} y ∧ OAI.NumberTheory.HeckeWeil.AR.cadd (g.round x) y = 0 := by
  obtain ⟨f,hf,l,c⟩ := hx.complements
  let d (i : Fin g.mirror.n) := f (g i.rev.succ)
  have a : Antitone d := fun _ _ h =>
    hf (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr h)))
  have p := g.mirror.supports_flag d
  refine ⟨_,⟨p.simple,p.cases_cut m.level_top m.level_bot
    (fun _ => by rw [g.mirror.cut_flag a]; exact l _)⟩,?_⟩
  apply Levels.Mirror.cadd_eq (g := g)
  exact ⟨g.supports_round x,p,fun i => by
    rw [g.cut_round, g.mirror.cut_flag a]
    simpa [d] using c (g i.succ)⟩

end Meter
end OAI.NumberTheory.ShaFiniteness
