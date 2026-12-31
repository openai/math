module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model.Coin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold

/-! # Physical reshuffling from mergers -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Cardinal
variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {M : Type} {d : M → Model k P} {B : Stage d} {ok : B.Fold → Prop}

theorem Merges.reshuffle (h : B.Merges ok) (b : M) (s : Scores A (d b).R)
    (hp : ∀ f, ok f → s.Pres s 1 (f.atModel b)) :
    (d b).Reshuffle s := by
  classical
  intro I hc
  have h0 : #(∅ : Set P.I) < P.κ :=
    lt_of_le_of_lt ((mk_le_aleph0_iff.mpr Set.countable_empty).trans aleph0_le_continuum) P.large
  obtain ⟨f,i,hf,hm,_⟩ := h.pack I ∅
    ((mk_le_aleph0_iff.mpr hc).trans aleph0_le_continuum) h0 (by simp)
  refine ⟨i, f.atModel b, hp f hf, fun J hJ x hx => (d b).mono ?_ (f.supp hx)⟩
  intro j hj
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_singleton.mpr (hm.row t (hJ ht))

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
