module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.ActiveTest
import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPairAttain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Unbox

/-! If sections can be read in an active extension,
the rational core cut itself can be read. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension

open scoped Ac
open ArithmeticIntersections WireSys Arith
open Filter hiding map_sup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
  {e : T.Active y} {S : WireSys B.R.N} (E : e.Extension S) (A : T.Atlas) [A.Valid]
  [e.Front A] [S.Attained] [e.R.Ambient] [SecondCountableTopology T.K] [KernelAPI]

theorem of_sections {X} {x : (E.model.bundle X).Cut}
    (hx : e.tower.sample.Core _ x) (hr : (E.model.bundle X).Rational x)
    (h : ∃ᶠ w in atTop, ∃ (hw : 0 ≤ w), ∃ q, E.model.pair X (A.wire hw) q =
      (e.atlas A).label.source.sections e.tower.sample w (E.model.bundle X) x) :
    ∃ p, E.model.cut p = x := by
  refine E.model.attain_pair x fun ε he => ?_
  have := e.front_valid A
  obtain ⟨p⟩ := (inferInstance : Nonempty Nat.Primes)
  obtain ⟨w,⟨hw,q,k⟩,-,u,i,V,ms,pos,-,-,wide,small⟩ := (h.and_eventually
    ((e.front_good A).unbox (by norm_num) (e.atlas A).tapeValid (e.atlas A).labelValid
      hx hr (p := p) ((e.atlas A).uses.symm ▸ Set.mem_univ _) he)).exists
  refine ⟨_,S.pre (X ◁ₐ A.rad p pos.le hw)
    (q ⊔ S.ten.lcyl X (E.extend (A.kernel y hw (i.bar ms)))),wide,?_⟩
  rw [E.model.pair_pre_right,map_sup,k,E.model.pair_lcyl,E.kernel_cut A]
  exact small

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension
