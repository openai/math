module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeRetail

/-!
# Horizontal link across exchange diamond
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


namespace Office
variable {L : Type*} [CompleteLattice L] [Ranked L]
variable {p : Office L} {a b c d : L}

lemma shuffle (h : p.Good) (s : a ≤ b) (t : c ≤ d)
    (hb : p.reg b) (hc : p.reg c)
    (bot : b ⊓ c = a) (top : b ⊔ c = d) (tot : p.d d - p.d c = p.d b - p.d a) :
    ∃ f, (p.cell s).Link (p.cell t) f ∧ ∀ x, (f x).val = x.val ⊔ c := by
  subst a d
  let f (x : RankIcc s) : RankIcc t :=
    ⟨x.val ⊔ c, le_sup_right, sup_le_sup x.upper le_rfl⟩
  have ret (x) : (f x).val ⊓ b = x.val := by
    dsimp [f]; rw [sup_inf_assoc_of_le _ x.upper, inf_comm c b,
      sup_eq_left.mpr x.lower]
  have infc (x : RankIcc s) : x.val ⊓ c = b ⊓ c :=
    (inf_le_inf_right _ x.upper).antisymm (le_inf x.lower inf_le_right)
  refine ⟨f,⟨?_, ?_, ?_, ?_, ?_⟩,fun _ => rfl⟩
  · intro y
    refine ⟨⟨_, le_inf (inf_le_right.trans y.lower) inf_le_left, inf_le_right⟩,
      RankIcc.ext ((inf_sup_assoc_of_le b y.lower).trans (inf_eq_left.mpr y.upper))⟩
  · intro x y
    constructor
    · intro le
      change x.val ≤ y.val
      rw [← ret x, ← ret y]
      exact inf_le_inf_right _ le
    · exact fun le => sup_le_sup le le_rfl

  · intro x
    simp only [f,RankIcc.rk_eq]
    have j := rk_sup_add_rk_inf x.val c
    rw [infc] at j; linarith
  · intro x
    refine ⟨fun hx => ?_,fun hx => h.sup hx hc⟩
    change p.reg x.val
    exact ret x ▸ h.inf hx hb
  · intro x hx
    have j := h.supermod (x := x.val) hx hc
    have k := h.supermod (x := (f x).val) (h.sup hx hc) hb
    have e : (f x).val ⊔ b = b ⊔ c := by
      dsimp [f]; rw [sup_right_comm,sup_eq_right.mpr x.upper]
    rw [ret,e] at k
    rw [infc] at j
    simp only [cell,f] at *
    linarith

end Office

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
