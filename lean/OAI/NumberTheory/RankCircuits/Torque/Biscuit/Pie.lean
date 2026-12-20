/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Cream

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink

open Ballet Sticky


variable [PlaceAPI] {z : Archive} {F : Cab z} {ε : ℝˢ}
  {d : Recipe} {q : Strip} {j : ℕ} {m : ℕˢ} {D : Rotor z.Spect m}

section
omit [PlaceAPI]

lemma Oval.oven (e : Oval ε) (q : Strip) : Oven ε (q.slot ε) := by
  xtrop only [e,q.slot_a ε,q.slot_t e.1,q.slot_ell ε,q.s_pos,q.amp_pos,q.pos]

lemma Oval.eps (e : Oval ε) : Collision.Eps ε := by xtrop

lemma Oval.thin (e : Oval ε) (q : Strip) : (q.slot ε).t ≺ 1 := by
  xtrop only [e,q.slot_t e.1]

end

structure Pie (F : Cab z) (d : Recipe) (q : Strip) (j : ℕ) (ε : ℝˢ)
    {m : ℕˢ} (D : Rotor z.Spect m) : Prop extends
    Scoring d q j ε (q.slot ε).t (hpGet F.air.mix) (hpGet F.air.probe) D where
  oval : Oval ε
  lo : 0 < j
  hi : j ≤ d.N

lemma Oval.pie (e : Oval ε) (F : Cab z) (p : 0 < j) (u : j ≤ d.N) (q : Strip) :
    ∃ (m : ℕˢ) (D : Rotor z.Spect m), Pie F d q j ε D := by
  obtain ⟨m,D,h⟩ := scoring_exists d q j ε _ p u e.1.le (by xtrop)
    (q.slot ε).t_pos (by xtrop only [e.oven q]) (e.thin q) _ _ F.air.orth_mix_probe.symm
  exact ⟨m,D,h,e,p,u⟩

abbrev steam (F : Cab z) (d : Recipe) (q : Strip) (j : ℕ) (ε : ℝˢ) (k : ℝ) : Paint z.Spect :=
  braid F (cue d q ε j k)

namespace Pie
variable (h : Pie F d q j ε D)
include h

lemma oven : Oven ε (q.slot ε) := h.oval.oven q

lemma stroke : D.k = braid F (fun i => marker d q (reg j i) ε) := h.k

lemma t_pitch (s) : ((D.k s : ℝˢ)/shearBase) ≺ 1 := by
  rw [h.stroke,braid_eq]; exact marker_small d q h.oval _ _

lemma t_cue (k s) : steam F d q j ε k s ≺ 1 := by
  rw [steam,braid_eq]; exact cue_small d q h.oval _ _ _

lemma butter (k) :
    Butter F (q.slot ε) D (steam F d q j ε k) (wrap F (chime d q ε k)) := by
  refine ⟨h.valid,by xtrop only [h.wide,h.oval.thin q],
    by rw [h.stroke]; exact braid_tin _ _,fun s => by xtrop only [h.t_pitch s],
    braid_tin _ _,fun s => by xtrop only [h.t_cue k s], wrap_tin _ _,?_, fun s => ?_⟩
  · have u := h.angle
    unfold wrap chime
    standardize with u
    intro s i
    exact congrArg (_ * ·) (u s i)
  rw [h.stroke,steam,braid_eq,braid_eq,wrap,icomp_apply]
  exact pitch d q h.oval h.lo h.hi _ _ _

lemma bill : hexp D.w ≼ₐ[ε⁻¹] 1 := by
  rw [h.w,show hexp (std (q.taxLog d)) = std (Real.exp (q.taxLog d)) by standardize; rfl]
  xtrop only

lemma rig : Rig F (q.slot ε) D.k :=
  ⟨h.oven.good, fun i => by
    unfold phase
    xtrop only [h.t_pitch i,q.slot_a ε,q.s_pos], ((h.butter 0).2.2.1).wing⟩

lemma breeze (k) : Breeze F (q.slot ε) (steam F d q j ε k) :=
  ⟨h.oven.good, fun i => by xtrop only [h.t_cue k i,q.slot_a ε,q.s_pos],
    (braid_tin _ _).wing⟩

end Pie

def infusion (F : Cab z) (d : Recipe) (q : Strip) (ε : ℝˢ) (R : Card) :=
  (ε * std (q.δ d)) • icing d q F R

def salt (s : Dir) : Card := ⟨fun i => -s.b i, fun i => -s.m i⟩

def Star (F : Cab z) (d : Recipe) (q : Strip) (ε : ℝˢ) (D : Rotor z.Spect m) (s : Dir)
    (o : Orders z.Spect) :=
  hpFree D.strip o ∧
  icing d q F (salt s) = (2:ℝˢ) • D.paint o ∧
  ∀ R : Card, R.Sorted s 0 → Glaze z D o (infusion F d q ε R)

namespace Pie
variable (h : Pie F d q j ε D)
include h

lemma star (s : Dir) : ∃ o, Star F d q ε D s o := by
  obtain ⟨o,f,b⟩ := h.winds s
  simp only [← icing_strike d q F] at b
  refine ⟨o,f,?_,fun R a => ?_⟩
  · let Z : Card := ⟨0,0⟩
    have e : icing d q F Z = 0 := by
      apply arr_ext
      intro i
      rw [icing,braid_eq,band_eq]
      dsimp [Z]
      standardize; simp
    rw [show salt s = Z.rank s 1 by simp [salt,Z,Sticky.Card.rank],
        (b Z).2,e,zero_add,mul_one,std_ofNat]
  · have p : ∀ i, |infusion F d q ε R i| ≤ 1 := icing_small d q F R (by xtrop only [h.oval])
    refine ⟨⟨icing_few ..,fun i => (p i).trans (by xtrop only)⟩,p,?_⟩
    have c := (b R).1 a
    have u : 0 ≤ ε * std (q.δ d) := mul_nonneg h.oval.1.le (by standardize; exact (q.δ_pos d).le)
    unfold infusion
    generalize icing d q F R = y at c ⊢
    standardize with c u
    intro i j v w
    exact mul_le_mul_of_nonneg_left (c _ _ v w) u
