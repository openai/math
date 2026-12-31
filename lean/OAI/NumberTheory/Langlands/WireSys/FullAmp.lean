module

public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.UL.TailAmp
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpRange

/-! # Existence of full amplification -/

open Filter

namespace OAI.NumberTheory.Langlands.WireSys

variable {N : Ac.{0}} [Tensor N] {S : Store.{0}} {B : ChartBook S}

public theorem full_amp [RankQuotients.{0}] (P : WireSys N) (K : PackOn B N)
    (s : K.Small P.mass) :
    ∃ (Q : WireSys N) (A : P.Amplifier K Q), A.Full := by
  let U : UFrame B.Chart := ⟨Ultrafilter.of B.tails⟩
  let T i := P.spectate _ (s i)
  have b : Bdd U T :=
    fun X => ⟨P.mass X, Eventually.of_forall fun i => ((P.spectateEmb _ (s i)).mass_eq X).ge⟩
  obtain ⟨R, ⟨v⟩⟩ := b.exists_ul
  have t : Tendsto id U.f B.tails := tendsto_id'.mpr (Ultrafilter.of_le B.tails)
  obtain ⟨A, _⟩ := v.tail_amp s t (fun i => Emb.id (T i))
  obtain ⟨D, d, _⟩ := A.range_amp
  exact ⟨_, D, d⟩

end OAI.NumberTheory.Langlands.WireSys
