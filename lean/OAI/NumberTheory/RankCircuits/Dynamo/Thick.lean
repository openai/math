module
public import OAI.NumberTheory.RankCircuits.Dynamo.Residual
public import OAI.NumberTheory.RankCircuits.Dynamo.Primitive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- A nondecreasing primitive with infinitesimal average charge (relative to D). -/
structure Light (i : ℕˢ) (D : 𝕜) (F : ℕˢ → 𝕜) : Prop where
  legal_F : Legal F
  step (r) : r < len i → F r ≤ F (r+1)
  total : F (len i) - F 0 ≺ rn (len i) * D

/-- Full along this light charge. -/
def Thick (i : ℕˢ) (D : 𝕜) (P : ℕˢ → Prop) :=
  ∃ F, Light i D F ∧ ∀ r, r < len i → F (r+1)-F r ≺ D → P r

variable {i : ℕˢ} {D : 𝕜} {F : ℕˢ → 𝕜} {a b n : ℕˢ}

theorem Light.mono (h : Light i D F) (ab : a ≤ b) (k : b ≤ len i) :
    F a ≤ F b :=
  on_interval h.legal_F ab (by xrtrop +cash)
    (fun r _ e => h.step r (e.trans_le k))

variable {P Q : ℕˢ → Prop}

/-- On any substantial interval, two such properties hold somewhere, even
with different starting offsets. -/
theorem Thick.pair (p : Thick i D P) (q : Thick i D Q)
    (big : len i ≤ 8*n) (x : a+n ≤ len i) (y : b+n ≤ len i) :
    ∃ r, r < n ∧ P (a+r) ∧ Q (b+r) := by
  obtain ⟨F,h,p⟩ := p
  obtain ⟨G,k,q⟩ := q
  have lf : Legal F := h.legal_F
  have lg : Legal G := k.legal_F
  obtain ⟨r,s,z⟩ := step_exists (F:=fun r => F (a+r) + G (b+r)) (by legal)
    (show 0 < n by xrtrop +cash) (by xrtrop +cash)
  have ha : a+r < len i := by xrtrop +cash only [x,s]
  have hb : b+r < len i := by xrtrop +cash only [y,s]
  suffices F (a+r+1)-F (a+r) ≺ D ∧ G (b+r+1)-G (b+r) ≺ D from
    ⟨r,s,p _ ha this.1,q _ hb this.2⟩
  have f : F 0 ≤ F a := h.mono (by xrtrop +cash) (by xrtrop +cash only [x])
  have g : G 0 ≤ G b := k.mono (by xrtrop +cash) (by xrtrop +cash only [y])
  have ratio : 0 < ρ n ∧ rn (len i) ≼ ρ n := by xrtrop +cash only [big,x]
  simp only [← add_assoc,add_zero] at z
  trop [h.total,k.total,h.step _ ha,k.step _ hb,h.mono x le_rfl,k.mono y le_rfl]

theorem Thick.pick (p : Thick i D P)
    (big : len i ≤ 8*n) (x : a+n ≤ len i) :
    ∃ r, r < n ∧ P (a+r) :=
  let ⟨r,s,h,_⟩ := p.pair p big x x
  ⟨r,s,h⟩

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
