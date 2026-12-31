module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Market
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Relay.RelayContract

/-!
# Scheduling

Slots of control:
* metar (independent of the scale)
* summer season (fixed large scale supporting paired plans)
* any small physical scale unit
* window, tier and tolerance
* any offset region therein, any station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {L : Patch l} {h : L.Fit} {K : Type} {M : Program h K}
  {I : Type} {U : UFrame I} {q : ℕ → S.QuakeShape} {r : Station I l q}
  {A : Badges} {d δ : ℝ} {a : L.Around d δ r A}
  {Ω : Set (Offset S.n F)} {ρ : ℝ}

  [GenericKit.{0}]
  {N : LabelKit} {R : RateAtlas N} {f : Fleet R p} {T : f.Round I}
open Rates Engine _root_.Topology Patch
variable {v : PieSeason} {F₀ : S.Metar} {n : ℕ}
namespace Program

def Climate (M : Program h K) (F₀ : S.Metar) :=
  ∀ᶠ s in atTop, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), M.Dry F₀ s ρ

lemma summers [Finite K] (lie : S.OkLie) (price : f.PriceLaw)
    (echo : ∀ᶠ s in atTop, Echo f S s) (g : M.Good) (cl : M.Climate F₀) (pos : 0 < d) :
    ∃ v, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ V ∈ 𝓝 M.g₀, ∃ δmax > 0, ∃ n,
      ∀ Ω ⊆ V, ∀ δ ∈ Set.Ioc 0 δmax, M.Summer f F₀ v d δ ρ Ω n := by
  obtain ⟨A,_,issue⟩ := g.yearly F₀ 1 le_rfl
  simp only [Real.rpow_one] at issue
  have margin : ∀ᶠ s in atTop, s⁻¹ ≤ M.step ^ 2 * M.κ / 2 :=
    tendsto_inv_atTop_zero.eventually (ge_mem_nhds
      (half_pos (mul_pos (pow_pos g.step _) g.κ)))
  have cap : ∀ᶠ s in atTop, (Rates.cap s)⁻¹ ≤ M.j * M.reach := by
    have t : Tendsto Rates.cap atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num))
    exact t.inv_tendsto_atTop.eventually (ge_mem_nhds (mul_pos g.j g.reach))
  obtain ⟨s,⟨⟨⟨⟨⟨iss,week⟩,echo⟩,dry⟩,af⟩,mg⟩,cp⟩ :=
    ((((((issue.and (price.heat S.chassis)).and echo).and cl).and g.afloat).and margin).and cap).exists
  obtain ⟨ε,hε,u,hu,is⟩ := iss
  let v : PieSeason := ⟨s,s,A * Real.log s,ε,u⟩
  refine ⟨v,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hu,dry,g.close.filter_mono nhdsWithin_le_nhds,
      g.beam lie (v := v) hε pos] with ρ valid dry close beam
  obtain ⟨V,hV,δm,δp,b⟩ := beam
  obtain ⟨W,w,hw⟩ := exists_compact_mem_nhds M.g₀
  obtain ⟨n,tier⟩ := (g.tier valid.1 w).exists
  refine ⟨V ∩ W,inter_mem hV hw,δm,δp,n,fun Ω sub δ dd =>
    ⟨week,echo,is,valid,af,?_,?_,tier Ω (sub.trans Set.inter_subset_right),
      close,mul_pos g.reach valid.1,dry,b _ (sub.trans Set.inter_subset_left) _ dd⟩⟩
  · rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left mg valid.1.le).trans_eq ?_
    unfold error; ring
  · rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left cp valid.1.le).trans_eq ?_
    unfold height depth; ring

end Program

variable [Serre.Available.{0}]

/-- Richness needed for two-slot stations in the theorem. -/
def RichPatch (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I y} {U : UFrame I} [U.CI] {r : Station I l y} {A} (T : f.Round I)
    (_ : r.Valid U A) {L : Patch l} (_ : L.Fit)
    {d δ} (_ : L.Around d δ r A) (hv : T.Valid r U A)
    (v : Viewport U) (_ : ∀ i, v.width i = 1),
    ((T.cap r A).book hv v).book.surface.Rich (r.Home U A)

namespace Program

variable [VelocityKit.{0}] [ShellAPI] [BT.AptAPI.{0}]

lemma Summer.forces (know : Know f l) (rich : RichPatch f l)
    (s : M.Summer f F₀ v d δ ρ Ω n) (g : M.Good) :
    M.Forces f d δ ρ Ω n := by
  intro I y U _ r A T hr a hv vv width D c add B H fee bound raw art
  have valid : c.Valid U :=
    hr.capsule_valid (fun i => know.rig.rankLaw (T.has i)) _ _
  have stock := rich T hr h a hv vv width
  refine g.finish s.valid.1 bound raw (art valid) _ stock (fun x => ?_) ?_
  · exact reel_bears know.rig know.kin know.det hr hv width stock s.tier s.close x
  obtain ⟨m,big,unif⟩ := microphone D h (sub_pos.mpr g.fraction.2) hr
  intro k E lo hi localprice
  have coupons := relay T know s hr a D bound k big unif width
  choose V _ eq using fun i => know.rig.member (T.has i)
  rw [← funext eq] at coupons
  have contract := Relay.contract V (f.gears S.chassis) coupons (split D)
  rw [funext eq] at contract
  have hp : 0 < H := lt_of_lt_of_le (div_pos s.valid.1 (Rates.cap_pos _)) (s.cap.trans bound)
  exact (contract.offers hv valid).pricing hp.le localprice

end Program

def Climatic (l : S.Scope p) : Prop :=
  ∀ {L : Patch l} {h : L.Fit} {K : Type} (M : Program h K), M.Good → ∃ F₀, M.Climate F₀

lemma law [VelocityKit.{0}] [ShellAPI] [BT.AptAPI.{0}]
    (know : Know f l) (rich : RichPatch f l)
    (price : f.PriceLaw) (echo : ∀ᶠ s in atTop, Echo f S s)
    (dry : Climatic l) :
    Law f l := by
  intro L h K _ M g d hd
  obtain ⟨_,cl⟩ := dry M g
  obtain ⟨v,e⟩ := Program.summers know.lie price echo g cl hd
  obtain ⟨rm,pr,z⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp e
  refine ⟨rm,pr,fun _ ρ => ?_⟩
  obtain ⟨V,hV,dm,p,n,h⟩ := z ρ
  exact ⟨V,hV,dm,p,n,fun Ω sub δ dd => (h Ω sub δ dd).forces know rich g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
