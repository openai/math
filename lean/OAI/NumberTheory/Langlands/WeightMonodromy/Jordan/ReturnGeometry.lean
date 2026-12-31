module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Visibility
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Reduction.Reduce
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Shift
import Mathlib.Tactic.LinearCombination

/-!
# Assembling the conservation/transfer steps

These lemmas are independent of the specific word data and layout
networks. They specialize the bias and coupling lemmas to our
admissibility and seal/stamp mechanism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {P : Pad} {I : Tags} {T U : Tube.{0}}

namespace Sheet

/-- Auxiliary balance: parallelism along full reading on small pad. -/
def rail (S : Sheet T P.paper I) (hp : Modest P.paper) : Fence T (Fin 0) :=
  .opp S.full S.back (S.bd_ev hp (budget_lit _)) S.opposite

variable (S : Sheet T P.paper I) (hp : Modest P.paper)

theorem rail_ev {x : Ink P.paper I} (hx : Budgeted x) : (S.rail hp).Sat (S.ev x) :=
  ⟨S.bd_ev hp hx, (S.parallel hx).ge, fun i => Fin.elim0 i⟩

theorem rail_p : (S.rail hp).Sat (S.rail hp).p := S.rail_ev hp (budget_lit _)

theorem rail_flag (R : Kernel P) : (S.rail hp).Sat (S.flag R) :=
  S.rail_ev hp (budget_lit _)

theorem rail_due (F : Fee P) : (S.rail hp).Sat (F.due S) :=
  (S.rail_flag hp _).add ((S.rail_flag hp _).smul _)

variable {S} {D : Sheet U P.paper I} {g : Beam T U}

theorem Copies.rail (h : S.Copies g D) : (S.rail hp).Copy g (D.rail hp) :=
  ⟨h.full, h.back, fun i => Fin.elim0 i⟩

variable {J : Tags} {R : Sheet T P.paper J} {f : Route I J}

theorem Finer.rail_ev (h : S.Finer R f) {x : Ink P.paper I} (hx : Budgeted x) :
    (R.rail hp).Sat (S.ev x) :=
  ⟨S.bd_ev hp hx, (h.parallel hx).ge, fun i => Fin.elim0 i⟩

theorem Finer.rail_flag (h : S.Finer R f) (K : Kernel P) :
    (R.rail hp).Sat (S.flag K) :=
  h.rail_ev hp (budget_lit _)

theorem Finer.rail_test (h : S.Finer R f) (F : Fee P) (A : Pack P I) (j : ℕ) :
    (R.rail hp).Sat (F.test S A j) :=
  (h.rail_ev hp (budget_lit _)).add
    (((h.rail_flag hp _).smul _).add ((h.rail_flag hp _).smul _))

end Sheet

namespace Fee

variable {L : Type} [Fintype L]

/-- Loss bound with coefficient k. If payment is still attained
exactly, it says there's no gain pairing against the prefix flag
and back. -/
def Loss (F : Fee P) (S : Sheet T P.paper I) (K : Kernel P)
    (z : Pt T) (ρ : H) (k : ℕ) : Prop :=
  z ⬝ S.flag K + z ⬝ S.back ≤ k * (z ⬝ F.due S - ρ)

/-- Initial biased state, at anchor. -/
structure Launch (F : Fee P) (S : Sheet T P.paper I) (K : Kernel P)
    (f : Fence T L) (c : Pt T) (m : ℕ) (z : Pt T) (ρ : H) : Prop where
  p : f.p = S.flag K
  back : f.back = S.back
  sat : f.Sat c
  sat_due : f.Sat (F.due S)
  biased : z = c + m • F.due S
  pay : ρ = z ⬝ F.due S

namespace Launch

variable {F : Fee P} {S : Sheet T P.paper I} {K R : Kernel P}
  {f : Fence T L} {c z : Pt T} {m k : ℕ} {ρ : H}

theorem sat_z (h : F.Launch S K f c m z ρ) : f.Sat z :=
  h.biased.symm ▸ h.sat.add (h.sat_due.smul _)

section small

variable (h : (flat R).Launch S K f c m z ρ) (le : K ≤ R)
  (opp : Near (c + f.p) 0)
include h le opp

/-- Seal at anchor. -/
theorem at_source : Seal S K R z m ρ := by
  have cert : Near (z + f.p) (m • S.flag R) := by
    have ht := h.sat.translate_add (h.sat_due.smul m) 1
    rw [one_pt, ← h.biased, flat_due] at ht
    exact ht.trans (by simpa only [zero_add] using opp.add (Near.refl (m • S.flag R)))
  refine ⟨h.sat_z.bd, ?_, h.p ▸ cert⟩
  have he := h.sat_z.translated_pr h.sat_due 1
  rw [one_pt, ← h.pay, cert.pr h.sat_due.bd, flat_due, smul_pr,
    S.flag_diag, h.p, pr_comm, S.flag_of_le le] at he
  exact he.symm

/-- Seal after grading. -/
theorem after {g : Beam T U} {D : Sheet U P.paper I} (copy : S.Copies g D)
    (bias : k < m) (loss : (flat R).Loss D K (g z) ρ k) :
    Seal D K R (g z) m ρ := by
  have hp : Near (g f.p) (D.flag K) := h.p.symm ▸ copy.flag K
  have hb : Near (g f.back) D.back := h.back.symm ▸ copy.back
  have hd := copy.due (flat R)
  have opp' := (opp.map g).trans g.near_zero
  have pres : g (c + (1 : ℕ) • f.p) ⬝ (flat R).due D = (c + (1 : ℕ) • f.p) ⬝ (flat R).due S := by
    have bd := hd.symm.bd (h.sat_due.bd.map g)
    rw [one_pt, opp'.pr bd, opp.pr h.sat_due.bd, zero_pr, zero_pr]
  rw [h.pay] at loss
  obtain ⟨_, _, e⟩ := g.conserve h.sat h.sat_due hp hb hd m 1 k (by simpa) h.biased pres loss
  rw [one_pt, one_pt, flat_due] at e
  exact ⟨h.sat_z.bd.map _, (h.at_source le opp).payment,
    e.trans (by simpa only [zero_add] using opp'.add (Near.refl (m • D.flag R)))⟩

end small
end Launch

section move

variable {F : Fee P} {S : Sheet T P.paper I} {D : Sheet U P.paper I} {K : Kernel P}
  {x : Pt T} {m : ℕ} {ρ : H} {g : Beam T U}

theorem Stamp.preserve_due (h : F.Stamp S K x m ρ) (copy : S.Copies g D)
    (k : F.Stamp D K (g x) m ρ) :
    g x ⬝ g (F.due S) = x ⬝ F.due S := by
  rw [(copy.due F).pr' k.proof.bd, k.exact_pay, h.exact_pay]

theorem Stamp.move (h : F.Stamp S K x m ρ) (copy : S.Copies g D)
    (k : F.Stamp D K (g x) m ρ) (a : ℕ) :
    Near (g (x + a • F.due S)) (g x + a • F.due D) := by
  have eqn : g x ⬝ g (a • F.due S) = x ⬝ a • F.due S := by
    rw [(g.near_smul _ _).pr' k.proof.bd, pr_smul, pr_smul, h.preserve_due copy k]
  exact (g.near_add eqn).trans
    (Near.rfl.add ((g.near_smul _ _).trans ((copy.due F).smul _)))

end move

section transfer

variable {Q : Pad} {F : Fee P} {S : Sheet T P.paper I} {B : Sheet T Q.paper I}
  {K : Kernel P} {x c z : Pt T} {m a d : ℕ} {ρ σ : H} {g : Beam T U} {f : Fence T L}
  {r : Reduction Q P}

/-- Transfer of a returned box.

* x is the small-scale state at anchor with a stamp.
* c is unbiased large-scale state, coupled to x.
* z is the biased large-scale state, using second bias a.
* Beam g grades both; g x stamped; g z obeys loss bound.
* At destination, on a sheet at each scale with shared tags, we
  already have admissibility of a body pulled from small alphabet.

This yields admissibility for the upgraded small-scale state. -/
theorem Stamp.transfer (hx : F.Stamp S K x m ρ)
    (hz : (r.fee F).Launch B (r.pullK ⊥) f c a z σ)
    (shift : Shift (S.rail hx.modest) f d x c)
    (sync : r.Sync B S)
    {D : Sheet U P.paper I} {B' : Sheet U Q.paper I}
    (copy : S.Copies g D) (copy' : B.Copies g B')
    (dest : F.Stamp D K (g x) m ρ)
    {k : ℕ} (bias : d * k < a) (loss : (r.fee F).Loss B' (r.pullK ⊥) (g z) σ k)
    {J : Tags} {M : Sheet U P.paper J} {N : Sheet U Q.paper J} {w : Route J I}
    (layout : r.Sync N M) (fine : M.Finer D w)
    {A : Pack P J} (ha : Good A) (hi : A ≤ blanket F.base)
    {j : ℕ} (had : (r.fee F).Admits N (g z) σ (r.pull A) j) :
    F.Admits M (g x + a • F.due D) (F.payment ρ a) A j := by
  have hp : Near (S.rail hx.modest).p f.p := by
    change Near S.full _
    rw [S.full_flag, hz.p]
    exact (sync.flag ⊥).symm
  have he := (sync.due F).symm
  have hr := S.rail_due hx.modest F
  -- The new payment fits in the old, large-scale payment.
  have heq : F.payment ρ a ≤ σ := by
    rw [hz.pay, hz.biased, payment, ← hx.exact_pay,
      shift.pair hr hz.sat_due hp he, ← F.diag S, he.diag hr.bd, ← smul_pr]
    exact add_pr ..
  -- Compare with the old test.
  refine ⟨ha, hi, had.pos, (mul_le_mul_of_nonneg_left heq (Nat.cast_nonneg j)).trans
    (had.bound.trans ?_)⟩
  have hw := fine.rail_test hx.modest F A j
  rw [(layout.test F ha j).pr' (hz.sat_z.bd.map g), hz.biased,
    ← (Near.rfl.add ((copy.due F).smul a)).pr hw.bd]
  -- Here use conservation after large bias.
  rw [hz.pay, hz.biased, Loss] at loss
  have hgp : Near (g f.p) (B'.flag (r.pullK ⊥)) := by rw [hz.p]; exact copy'.flag _
  have hgb : Near (g f.back) B'.back := by rw [hz.back]; exact copy'.back
  exact shift.dominates hr hz.sat_due hp he (copy.rail hx.modest)
    (hx.preserve_due copy dest) hgp hgb (copy'.due _) bias loss hw

end transfer
end Fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
