module

public import OAI.NumberTheory.Langlands.ULPlan.Seq
public import OAI.NumberTheory.Langlands.SeparatingFlags
import OAI.NumberTheory.Langlands.ULPlan.Flow
import OAI.NumberTheory.Langlands.RankLimit.ScoreTightLimit

/-!
# Stability of separation along rank ultralimits
-/

open Filter
open scoped Topology

namespace OAI.Probability.Langlands

open NumberTheory.Langlands

variable {I : Type*} {U : UFrame I}

private theorem d2_aux {L : I → Type*} {M : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {R : RankLimit U L (fun _ => 1) M}
    {f g : ∀ i, Score (L i)} {F G : Score M}
    (bf : U.SBounded f) (bg : U.SBounded g)
    (hf : R.HasScore f F) (hg : R.HasScore g G) :
    Tendsto (fun i => (f i).d2 (g i)) U.f (𝓝 (F.d2 G)) := by
  simpa using hf.d2_bounded hg bf bg

variable {C : I → Ac} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, LengthComplete (C i)]
  {D : Ac} [Abel D] [Measured D] [LengthComplete D]
  {P : ULPlan U C} {f : AF P.Seq D}

private theorem nd2_aux
    (h : P.Flow f (fun _ => 1))
    {X : P.Seq}
    (hlen : ∀ᶠ i in U.f, len (C i) (P.eval i X) = len D (f X))
    {J : Type*} [Finite J]
    {F G : ∀ i, Score (Sb (copies J (P.eval i X)))} {F' G' : Score (Sb (copies J (f X)))}
    (hf : (h.array J X).HasScore F F') (hg : (h.array J X).HasScore G G')
    (bf : U.SBounded F) (bg : U.SBounded G) :
    Tendsto (fun i => (F i).nd2 (G i)) U.f (𝓝 (F'.nd2 G')) := by
  simp only [Score.nd2, Sb.rk_top, copies.len_eq]
  apply ((d2_aux bf bg hf hg).div_const _).congr'
  filter_upwards [hlen] with i hi
  rw [hi]

public theorem sepAt_limit [∀ i, QLinear (C i)] [QLinear D]
    (f : AF (U.ranked C).Seq D) (hf : f.Exact)
    (hlim : ∀ X, Tendsto (fun i => len (C i) ((U.ranked C).eval i X))
      U.f (𝓝 (len D (f X))))
    {n : ℕ} {ε : ℝ} (hs : ∀ᶠ i in U.f, SepAt (C i) n ε) :
    SepAt D n ε := by
  intro s hs₁ hs₂
  obtain ⟨E, hE⟩ := U.eventually_exists.mp (hs.mono fun i hi => hi s hs₁ hs₂)
  obtain ⟨F, hF⟩ := U.eventually_exists.mp hE
  let P := U.ranked C
  let X : P.Seq := P.seqObj E ⟨_, hF.mono fun i hi => hi.1.le⟩
  have hfx : len D (f X) = 1 / n := tendsto_nhds_unique (hlim X)
    (tendsto_const_nhds.congr' (hF.mono fun i hi => hi.1.symm))
  have h : P.Flow f (fun _ => 1) :=
    ⟨hf, Eventually.of_forall fun _ => zero_le_one, by simpa using hlim⟩
  have hlen : ∀ᶠ i in U.f, len (C i) (P.eval i X) = len D (f X) :=
    hF.mono fun i hi => hi.1.trans hfx.symm
  let R := h.array (Fin n) X
  have hb : ∀ᶠ i in U.f, (F i).InRange (-20) 20 := hF.mono fun i hi => hi.2.1
  have hG := R.hasScore ⟨_, _, hb⟩
  refine ⟨f X, R.score F, hfx, hG.inRange hb, ?_, ?_⟩
  · unfold Score.switch
    apply ge_of_tendsto (nd2_aux h hlen
      (h.hasScore_replicate hG (Fin n))
      (h.hasScore_tile hG (Equiv.prodComm _ _)) ?_ ?_)
    · exact hF.mono fun i hi => hi.2.2.1
    · exact ⟨_, _, hb.mono fun i hi => hi.mapScore _⟩
    · exact ⟨_, _, hb.mono fun i hi => hi.mapScore _⟩
  · intro r hr
    unfold SepReq.disp
    have he := h.hasScore_replicate hG (Fin r.k)
    apply le_of_tendsto (nd2_aux h hlen he (h.hasScore_act he r.g) ?_ ?_)
    · exact hF.mono fun i hi => hi.2.2.2 r hr
    · exact ⟨_, _, hb.mono fun i hi => hi.mapScore _⟩
    · exact ⟨_, _, hb.mono fun i hi => (hi.mapScore _).mapScore _⟩

end OAI.Probability.Langlands
