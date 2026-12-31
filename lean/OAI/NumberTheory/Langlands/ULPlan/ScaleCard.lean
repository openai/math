module

public import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Cancelling unbounded lengths

Pass to a huge-cat plan weighted by yearly finite measurements; there is an
isomorphism invariant available which remembers more than extended real length.
Informally this is the sequence of real measurements modulo null sequences —
naturally an ordered additive group. Equal price and mono (or epi) imply iso.

Used in transversality checks for specializations: if an object pair has equal
price then so do their specializations. This works even on big objects. Thus,
for example, a map that was iso before specialization and whose specialization
is epi is still iso.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]

structure ScaleCard (P : ULPlan U C) where
  cost (i) : Length (C i) ℝ
  weight (i X) : P.weight i X = ENNReal.ofReal (cost i X)

namespace ScaleCard

variable {P : ULPlan U C} (s : ScaleCard P) [Serre.Available.{max u v}]

def Tie (X Y : P.cat) :=
  Tendsto (fun i => s.cost i (X.rep i) - s.cost i (Y.rep i)) U.f (𝓝 0)

variable {X Y Z : P.cat}

theorem tie (X : P.cat) : s.Tie X X := by simp [Tie]

theorem Tie.symm {s : ScaleCard P} (h : s.Tie X Y) : s.Tie Y X := by
  simpa only [Tie, neg_sub, neg_zero] using Tendsto.neg h

theorem Tie.trans {s : ScaleCard P} (h : s.Tie X Y) (k : s.Tie Y Z) : s.Tie X Z := by
  simpa only [Tie, sub_add_sub_cancel, add_zero] using Tendsto.add h k

omit [Serre.Available] in
theorem negligible (A : ∀ i, C i) :
    Tendsto (fun i => P.weight i (A i)) U.f (𝓝 0) ↔
      Tendsto (fun i => s.cost i (A i)) U.f (𝓝 0) := by
  simp_rw [s.weight]
  constructor
  · intro h
    have z := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at z
    exact z.congr fun i => ENNReal.toReal_ofReal ((s.cost i).nonneg _)
  · intro h
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

section raw

variable (X Y) (f : ∀ i, Mor (X.rep i) (Y.rep i))

theorem mono :
    (P.map X Y f).Monic ↔ Tendsto (fun i => s.cost i (f i).ker.obj) U.f (𝓝 0) := by
  rw [Mor.monic_iff_ker, ← le_bot_iff, ← P.sub_ker, ← P.sub_bot X, P.sub_le_iff]
  simp_rw [Length.eGap_bot]
  exact s.negligible _

theorem epi :
    (P.map X Y f).Epic ↔ Tendsto (fun i => s.cost i (f i).range.quot) U.f (𝓝 0) := by
  rw [Mor.epic_iff_range, ← top_le_iff, ← P.sub_range, ← P.sub_top Y, P.sub_le_iff]
  simp_rw [Length.eGap_top_left]
  exact s.negligible _

theorem index :
    s.Tie X Y ↔ Tendsto (fun i => s.cost i (f i).ker.obj - s.cost i (f i).range.quot) U.f (𝓝 0) := by
  unfold Tie
  have e i : s.cost i (X.rep i) - s.cost i (Y.rep i) =
      s.cost i (f i).ker.obj - s.cost i (f i).range.quot := by
    rw [← (s.cost i).ker_add_rk (f i)]
    have h := (s.cost i).sb_add_quot (f i).range
    change (s.cost i).rk (f i) + _ = _ at h
    rw [← h, ← sub_sub, add_sub_cancel_right]
    rfl
  simp_rw [e]

theorem raw_tie (h : (P.map X Y f).IsIso) : s.Tie X Y := by
  rw [s.index X Y f]
  have k := ((s.mono X Y f).mp h.monic).sub ((s.epi X Y f).mp h.epic)
  simpa only [sub_self] using k

theorem raw_cancel (z : s.Tie X Y) (h : (P.map X Y f).Monic ∨ (P.map X Y f).Epic) :
    (P.map X Y f).IsIso := by
  rw [s.index X Y f] at z
  cases h with
  | inl h =>
    apply h.isIso
    rw [s.mono] at h
    rw [s.epi]
    simpa only [sub_self, sub_sub_cancel] using h.sub z
  | inr h =>
    refine Mor.Monic.isIso ?_ h
    rw [s.epi] at h
    rw [s.mono]
    simpa only [add_zero, sub_add_cancel] using z.add h

end raw

variable {g : Mor X Y}

theorem invariant (i : g.IsIso) : s.Tie X Y := by
  obtain ⟨W,t,f,h,k⟩ := P.roof g
  exact (s.raw_tie W X t h).symm.trans (s.raw_tie W Y f (k ▸ h.seq i))

theorem Tie.cancel {s : ScaleCard P} (z : s.Tie X Y) (a : g.Monic ∨ g.Epic) : g.IsIso := by
  obtain ⟨W,t,f,h,k⟩ := P.roof g
  have iso := s.raw_cancel W Y f ((s.raw_tie W X t h).trans z)
    (k ▸ a.imp h.monic.seq h.epic.seq)
  rw [← k] at iso
  exact iso.of_seq_right h


variable {s}

theorem Tie.congr {W} (a : s.Tie X Y) (b : s.Tie Z W) : s.Tie X Z ↔ s.Tie Y W :=
  ⟨fun h => a.symm.trans (h.trans b), fun h => a.trans (h.trans b.symm)⟩

variable (s X Y) (S : ∀ i, Sb (X.rep i))

private def annual : P.cat :=
  P.obj (fun i => (S i).quot) (P.ok_epic (fun i => (S i).proj) (fun _ => Sb.proj_epic _) (P.ok_rep X))

private theorem quotient : s.Tie (P.sub X S).quot (annual X S) := by
  let f (i : I) : Mor (X.rep i) ((annual X S).rep i) := (S i).proj
  have e : (P.map _ _ f).Epic := P.map_epic _ _ (.of_forall fun i => (S i).proj_epic)
  have k : (P.sub X S).proj.ker = (P.map _ _ f).ker := by
    rw [Sb.ker_proj, ← P.sub_ker]
    exact P.sub_congr _ fun i => (S i).ker_proj.symm
  exact s.invariant ((P.sub X S).proj_epic.iso e k).hom_isIso

theorem quote (T : ∀ i, Sb (Y.rep i)) :
    s.Tie (P.sub X S).quot (P.sub Y T).quot ↔
      Tendsto (fun i => s.cost i (S i).quot - s.cost i (T i).quot) U.f (𝓝 0) :=
  (s.quotient X S).congr (s.quotient Y T)

end ScaleCard
end OAI.NumberTheory.Langlands.ULPlan

namespace OAI.NumberTheory.Langlands.ULPlan.ScaleCard

open scoped Ac

universe u v

section
variable {A : Ac} [Abel A] {X Y : A}
    {S : Sb X} {T : Sb Y} {f : Mor X Y}

theorem lift_epi_iff (h : f.Sends S T) :
    h.onQuot.Epic ↔ f.range ⊔ T = ⊤ := by
  rw [Mor.epic_iff_range]
  have e : h.onQuot.range = T.proj.push f.range := by
    rw [← Mor.range_seq, ← h.proj_onQuot, Mor.range_seq, S.proj_epic.range, Mor.push_top]
  rw [e, ← T.proj_epic.pull_injective.eq_iff, Mor.pull_push, Sb.ker_proj, Mor.pull_top]

theorem lift_mono_iff (h : f.Sends S T) :
    h.onQuot.Monic ↔ f.pull T = S := by
  rw [Mor.monic_iff_ker, ← S.proj_epic.pull_injective.eq_iff, ← Mor.ker_seq,
    Mor.pull_bot, Sb.ker_proj, h.proj_onQuot, Mor.ker_seq, Sb.ker_proj]

end

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable {P : ULPlan U C} {s : ScaleCard P} [Serre.Available.{max u v}]
variable {X Y : P.cat} {S : Sb X} {T : Sb Y} {f : Mor X Y}

variable (s) in
theorem tie_of_quot (pull : f.pull T = S) (top : f.range ⊔ T = ⊤) :
    s.Tie S.quot T.quot := by
  have d := Mor.sends_iff_pull.mpr pull.ge
  exact s.invariant (((lift_mono_iff d).mpr pull).isIso ((lift_epi_iff d).mpr top))

theorem Tie.pullback (z : s.Tie S.quot T.quot) (send : f.push S ≤ T)
    (top : f.range ⊔ T = ⊤) : f.pull T = S := by
  have d := Mor.sends_iff_push.mpr send
  exact (lift_mono_iff d).mp (z.cancel (.inr ((lift_epi_iff d).mpr top))).monic

theorem sleeve {A B : P.cat} {q : Sq X A} {r : Sq Y B} {g : Mor A B}
    (lo : s.Tie q.lo.quot r.lo.quot) (hi : s.Tie q.hi.quot r.hi.quot)
    (sq : q.Square r f g) (top : f.range ⊔ r.lo = ⊤) : g.IsIso := by
  apply (sq.monic (lo.pullback sq.carries.lo top)).isIso
  have top' : f.range ⊔ r.hi = ⊤ := top_unique (top.ge.trans (sup_le_sup le_rfl r.lo_le_hi))
  rw [sq.epic_iff, ← hi.pullback sq.carries.hi top', Mor.push_pull,
    inf_sup_assoc_of_le _ r.lo_le_hi, top, inf_top_eq]

end OAI.NumberTheory.Langlands.ULPlan.ScaleCard
