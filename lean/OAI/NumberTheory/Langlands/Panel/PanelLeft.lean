module

public import OAI.NumberTheory.Langlands.Panel.PanelBasic
public import OAI.NumberTheory.Langlands.PagesProd

/-! Restricting to the left subalphabet. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

variable {Ω Ω' : Type}
variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable (P : Panel (Ω × Ω') C D)

@[instance_reducible]
def left : Panel Ω C D where
  J := P.J
  proj p x t := P.proj (p.prod (.one Ω')) (Sum.elim x 0) t
  gate e := P.gate (e.prodCongr (Equiv.refl _))
  rate := P.rate
  rate_nonneg := P.rate_nonneg
  laws :=
    { idem _ _ _ _ := P.laws.idem ..
      lower _ _ _ _ he _ _ h _ :=
        P.laws.lower _ _ (by rw [Page.point_prod, Page.point_prod, he]) h _
      comm _ _ _ _ _ _ := P.laws.comm ..
      gate_one _ := P.laws.gate_one ..
      gate_mul e e' X := P.laws.gate_mul (e.prodCongr (.refl _)) (e'.prodCongr (.refl _)) X
      gate_proj _ _ _ _ _ := P.laws.gate_proj .. }
  exactJ := P.exactJ
  len_J := P.len_J
  rank_proj p x t X := by
    simpa only [Page.gauss, Page.dot_prod, Page.dot_zero_right, add_zero] using
      P.rank_proj (p.prod (.one Ω')) (Sum.elim x 0) t X
  rank_pair p x y := by
    simpa only [Page.dot_prod, Page.dot_zero_right, add_zero] using
      P.rank_pair (p.prod (.one Ω')) (Sum.elim x 0) (Sum.elim y 0)

@[simp] theorem rate_left : P.left.rate = P.rate := rfl

theorem slice_left (X) (z : BookPoint Ω) (t) : P.left.slice X z t = P.slice X (z.prod 0) t := by
  obtain ⟨ι,_,p,x,rfl⟩ := z.exists_page
  rw [← (Page.one Ω').point_zero, ← Page.point_prod, slice_point, slice_point]
  rfl

end OAI.NumberTheory.Langlands.Panel
