/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Boiler.Base
public import OAI.NumberTheory.RankCircuits.Pas.CRT
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Depth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
set_option synthInstance.maxSize 4096


namespace Pas

variable {K : Type} [Field K] [NumberField K] {S I : Type} {p : Nat.Primes}

def MantleStd (A : FinEmb K p → Gal(K/ℚ) → Matrix (S × I) (S × I) K) : Prop :=
  ∃ M : FinEmb K p → Matrix S S K,
    (∀ (w : FinEmb K p) i j, ‖w (M w i j)‖ ≤ 1) ∧
    (∀ v w, SamePrime v w → M v = M w) ∧
    (∀ v σ, A v σ = strand I (M (verticalAt v σ)))

lemma MantleStd.ok {A} (h : MantleStd (K:=K) (S:=S) (I:=I) (p:=p) A) :
    ∀ (v : FinEmb K p) (σ : Gal(K/ℚ)) i j, ‖v (σ (A v σ i j))‖ ≤ 1 := by
  obtain ⟨M,ok,_,r⟩ := h
  classical
  intro v σ i j
  rw [r,strand_apply,← verticalAt_apply]
  split
  · exact ok ..
  · simp


lemma MantleStd.lift [PlaceAPI] [Finite S] [Nonempty S] [Finite I]
    {A} (h : MantleStd (K:=K) (S:=S) (I:=I) (p:=p) A) (d : ℕ) :
    let c := adelicCost K + d * Real.log p.val + Real.log (Nat.card S)
    ∃ M : Matrix S S K, Integral (strand I M) ∧
      rowPrice M ≤ c ∧ rowPrice (strand I M) ≤ c ∧
      (∀ v σ i j, ‖verticalAt v σ (strand I M i j - A v σ i j)‖ ≤ (p.val : ℝ)⁻¹ ^ d) := by
  obtain ⟨N,ok,b,r⟩ := h
  obtain ⟨M,m,c,e⟩ := small_lift_matrix d N ok b
  have m' := integral_strand I m
  refine ⟨M,m',m.rowPrice_le.trans c,
    (m'.rowPrice_le.trans (rowHt_strand ..)).trans c, ?_⟩
  classical
  intro v σ i j
  rw [r,strand_apply,strand_apply]
  split
  · exact e ..
  · rw [sub_self,map_zero,norm_zero]; positivity


end Pas

variable {z : Archive} {p : HPrime}

namespace Pas
variable {A : z.main.localMat p}

/-- Vertically-local integral spectator endomorphism. -/
@[internal] def Mantle (A : z.main.localMat p) : Prop :=
  ★(MantleStd A)

lemma Mantle.ok (h : Mantle A) : z.main.OkLocal A := by
  standardize with h; exact h.ok

local notation "hang" => z.k.strand (Rest z)

lemma Mantle.lift [PlaceAPI] (h : Mantle A) (e : ℕˢ) :
    let c := z.k.adelic + e * p.log + hlog (hcard z.Spect)
    ∃ M : z.k.mat z.Spect z.Spect, z.main.OK (hang M) ∧ NF.price M ≤ c ∧
      NF.price (hang M) ≤ c ∧
      z.main.MatchDepth e (z.main.vertical p (hang M)) A := by
  have f : HFinite z.Spect := inferInstance
  have n : Nonempty z.Spect := inferInstance
  have i : HFinite (Rest z) := inferInstance
  standardize with f n i h
  exact h.lift e


end Pas

namespace Assembly.Cab.Boiler
variable [PlaceAPI]
variable {X : z.main.H.Obj} {F : Cab z} {K : Deck z p X} (B : Boiler F K)
variable {A : z.main.localMat p}

lemma mantle (h : Mantle A) : Bye B.steam (K.spin A) := by
  obtain ⟨M,ok,m,n,dep⟩ := h.lift B.e
  have he : (B.e:ℝˢ) ≤ volLong := by exact_mod_cast B.limit
  have price (x : ℝˢ) (hx : 0 ≤ x)
      (l : x ≤ z.k.adelic + B.e * p.log + hlog (hcard z.Spect)) :
      pin.Mod (x / z.main.n) := by
    trop only [hx,l,he,B.logp,z.spect_mod,z.rd_mod]
  have u := price _ (NF.price_nonneg M) m
  have v := price _ (NF.price_nonneg _) n
  have cheap : z.main.Cheap (z.k.strand (Rest z) M) := v.mono (by trop only)
  have ox := z.main.okLocal_vertical.mpr (ok.integralAt p)
  rw [← Deck.spin_congr B.depth ox h.ok dep]
  exact B.lift_bye
    (z.main.home_spec_ver B.d.slot B.d.prime B.d.mode.valid B.d.mode.valid
      cheap (B.d.flies ox)) (B.link ox)
    ((F.dawn_ret B.ns).spectator (by trop only [B.good]) M u)


lemma mantle_mist (h : Mantle A) (u : z.main.UnitLocal A) :
    Mist (z.main.G.res (Q 1000000)) (K.unit A • B.steam) B.steam :=
  Bye.mist B.loft (by rw [K.unit_hom u]; exact B.mantle h)
