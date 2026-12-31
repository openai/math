module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Net

/-!
# Net size estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


/-- Literal-only drift (also applies to steps, not to legacy marks). -/
def Dials.wob (h : Dials) : ℚ := h.beta + h.z

lemma Dials.wob_pos (h : Dials) : 0 < h.wob := add_pos h.beta_pos h.z_pos

namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

/-- Upward gain (net minus nominal) per token. Easier to reason
on this syntax than repeatedly computing physical sizes. -/
def gain (S : Scheme) (h : Dials) (t : Token) : ℚ :=
  let c := S.tone t.addr.lane
  match t.kind with
  | .mark .. => if c = .literal then h.z else thin h.n
  | .step .. => if c = .old then 0 else h.enlarged - mesh h.n
  | .dust .. => if c = .literal then 0 else h.beta

section
variable (S : Scheme) (h : Dials) (t : Token)

lemma gain_nonneg : 0 ≤ S.gain h t := by
  have : 0 ≤ h.enlarged - mesh h.n := by linarith [h.enlarged_lo,h.beta_pos]
  simp only [gain]
  split
  · exact ite_nonneg h.z_pos.le (thin_pos _).le
  · exact ite_nonneg le_rfl this
  · exact ite_nonneg le_rfl h.beta_pos.le

lemma gain_bound {w : ℚ} (g : h.wob ≤ w)
    (m : S.tone t.addr.lane ≠ .literal → thin h.n ≤ w) :
    S.gain h t ≤ w := by
  unfold gain; dsimp only; split
  · split
    · exact (le_add_of_nonneg_left h.beta_pos.le).trans g
    · exact m ‹_›
  · split
    · exact h.wob_pos.le.trans g
    · refine le_trans ?_ g
      unfold Dials.wob
      linarith [h.enlarged_hi]
  · split
    · exact h.wob_pos.le.trans g
    · exact (le_add_of_nonneg_right h.z_pos.le).trans g

end

namespace Legible

variable (k : S.Legible d T) {t : Token}
include k

lemma width_dust (a : t ∈ T.kit.tokens) {F} (e : t.kind = .dust F) :
    t.width S.col = -1 := by
  simp [Token.width,k.slot a,e,k.dust_shape a e,face]

lemma gain_eq (a : t ∈ T.kit.tokens) :
    (S.brush (dials d) t).p.net - t.width S.col = S.gain (dials d) t := by
  cases e : t.kind with
  | step =>
    rw [k.step_width a e]; change _ - mesh (dials d).n = _
    simp [gain,Scheme.brush,Pigment.net,Pigment.foot,Pigment.debit,Dials.step,e]
    split <;> simp
  | dust =>
    rw [k.width_dust a e]
    by_cases b : S.tone t.addr.lane = .literal
    · norm_num [gain,Scheme.brush,Pigment.net,e,b,literal_foot,literal_debit]
    · simp [gain,Scheme.brush,Pigment.net,e,b,old_foot,old_debit]
  | mark =>
    simp [Token.width,gain,Scheme.brush,Pigment.net,Pigment.foot,Pigment.debit,e]

lemma net_diff (a : A ⊆ T.kit.tokens) :
    S.net d A - A.width S.col = ∑ t ∈ A, S.gain (dials d) t := by
  rw [net_eq,Tokens.width,←sum_sub_distrib]
  exact sum_congr rfl fun _ m => k.gain_eq (a m)

lemma net_nonneg (a : A ⊆ T.kit.tokens) :
    0 ≤ S.net d A - A.width S.col := by
  rw [k.net_diff a]
  exact sum_nonneg fun _ _ => gain_nonneg ..

lemma net_lit (a : A ⊆ T.kit.tokens) (p : ∀ t ∈ A, S.tone t.addr.lane = .literal) :
    S.net d A - A.width S.col ≤ A.card * (dials d).wob := by
  rw [k.net_diff a,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun t m => gain_bound _ _ _ le_rfl (fun n => (n (p t m)).elim)

lemma net_drift (a : A ⊆ T.kit.tokens) :
    S.net d A - A.width S.col ≤ A.card * (dials d).drift := by
  rw [k.net_diff a,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ _ => gain_bound _ _ _ (le_add_of_nonneg_right (thin_pos _).le)
    (fun _ => le_add_of_nonneg_left (dials d).wob_pos.le)

end Legible
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
