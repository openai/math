module
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.RankedMoments

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sway
import OAI.NumberTheory.Langlands.IndepPair.DegreeReverseSlice
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments

/-! Tensor formula for residuals via slicing twice. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

set_option autoImplicit false

variable [Degree.EnergyAPI.{0}]
variable {L M N : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice N] [Ranked N] [CutOK N]
    {P : IndepPair L M N} {D : Degree L} {E : Degree M} {H : Degree N}
    {x y : L} {t r b e s r' b' e' : ℝ}


private lemma tensor (hp : P.Reverse D E H) (h : RMS D t r b e) (k : RMS E s r' b' e') :
    RMS H (t+s) (r*r') (b*r' + r*b') (e*r' + r*e' + 2*b*b') := by
  have f : H.hn.L2 := hp.hn.symm ▸
    (h.finite.mapScore P.leftHom).add' (k.finite.mapScore P.rightHom)
  have ht := P.mean_tensor D.hn_l1 E.hn_l1
  rw [← hp.hn,Degree.mean_hn,Degree.mean_hn,Degree.mean_hn,h.mass,k.mass] at ht
  refine ⟨f,by rw [P.rk_top,h.mass,k.mass],by rw [ht,← h.bias,← k.bias]; ring,?_⟩
  rw [ht,H.ef.energy_eq_pair f,hp.hn,P.pair_tensor_self h.finite k.finite,
    h.mass,k.mass,Degree.mean_hn,Degree.mean_hn,← D.ef.energy_eq_pair h.finite,
    ← E.ef.energy_eq_pair k.finite,← h.error,← k.error,← h.bias,← k.bias]
  ring


private lemma flatten {h : x ≤ y} {hx : D x ≠ ⊥} {hy : D y ≠ ⊥} {u v : RankIcc h}
    (s : Sway (D.slice h hx hy) u v t r b e) :
    Sway D u.val v.val t r b e := by
  obtain ⟨l,hu,hv,f⟩ := s
  have U := (D.slice_ne_bot_iff ..).mp hu
  have V := (D.slice_ne_bot_iff ..).mp hv
  have k : u.val ≤ v.val := l
  have he := D.ef.slice_sliceEnergy h hx hy l
  rw [D.slice'_eq _ hx hy,Degree.sliceEnergy_eq _ _ hu hv,Degree.slice'_eq _ _ hu hv,
    D.sliceEnergy_eq _ U V,D.slice'_eq _ U V] at he
  have ht : (D.slice k U V).total = ((D.slice h hx hy).slice l hu hv).total := by
    rw [Degree.total_slice,Degree.total_slice,Degree.slice_apply,Degree.slice_apply,
      ← D.coe_of_ne_bot U,← D.coe_of_ne_bot V,← D.coe_of_ne_bot hx]
    simp [← EReal.coe_sub]
  exact ⟨k,U,V,⟨by rw [← Degree.energy_lt_top,← he,Degree.energy_lt_top]; exact f.finite,
    by simpa [RankIcc.rk_eq] using f.mass,
    by rw [ht]; exact f.bias,
    by rw [← he,ht]; exact f.error⟩⟩


set_option backward.isDefEq.respectTransparency.types false in
private lemma rhs {u v : M} (hp : P.Reverse D E H) (h : RMS D t r b e)
    (k : Sway E u v s r' b' e') :
    Sway H (P.right u) (P.right v) (t+s) (r*r') (b*r' + r*b')
      (e*r' + r*e' + 2*b*b') := by
  obtain ⟨l,hu,hv,m⟩ := k
  exact ⟨_,_,_,tensor (hp.swap.sliceLeft l hu hv).swap h m⟩

theorem swayLaw : SwayLaw where
  tensor hp h k := by
    obtain ⟨l,hx,hy,m⟩ := h
    exact flatten (rhs (hp.sliceLeft l hx hy) m k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
