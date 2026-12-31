module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen.Coupon
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen.Spill
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Lead

/-! # Deposit a reading obtained with a carrier sleeve -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {H : T.Sky} {e : Spool f U}

omit [Serre.Available.{0}] [Db.Law] in
private lemma slack {ι : Type} [Finite ι] (s : ι → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ (z : ℚ) (γ : ℝ), 0 < γ ∧ γ ≤ 1 ∧ (∀ i, γ ≤ s i) ∧ 1 < z * γ := by
  obtain ⟨γ,h,m⟩ := (finite_range s).insert 1 |>.isCompact.exists_isLeast (insert_nonempty ..)
  have pos : 0 < γ := by
    rcases h with rfl | ⟨i,rfl⟩
    · exact one_pos
    · exact hs i
  obtain ⟨z,hz⟩ := exists_rat_gt (1 / γ)
  exact ⟨z,γ,pos,m (mem_insert _ _),fun i => m (Or.inr ⟨i,rfl⟩),
    (div_lt_iff₀ pos).mp hz⟩


open Filter
open scoped _root_.Topology
variable (C : Screen H e) [ArcticLaw] [TundraLaw]

lemma bounded : H.Bounded C.y C.ψ C.φ := by
  obtain ⟨B,pos,h⟩ := ArcticLaw.bounded C.watch C.hom
  refine ⟨B,pos, (h (Cuisine.Aim T.L.Wide T.L T.a)).mono ?_⟩
  intro n bound p hp fee q
  obtain ⟨core⟩ := C.issued.yp e hp
  obtain ⟨Z,g,hg,val⟩ := C.coupon hp core _ _ q
  rw [← val]
  exact bound _ _ _ _ hg

lemma deposited [HaveLocale] {Ω : Worth.Mask S} {r : Offset S.n K → ℂ}
    (fc : H.Forecast C.y C.ψ C.a Ω r) (nz : C.a ≠ 0)
    (g : Offset S.n K) (hg : g ∈ closure (Ω : Set _))
    (w : S.FanMap) (robust : ∀ᶠ h in 𝓝 g, w.Slides H.x.v h)
    (b : Worth.Mask S) (slides : ∀ h ∈ closure (b : Set _), w.Slides H.x.v h) :
    ∃ z : ℝ, C.φ (r g) = (C.a * T.m.factorial) * z ∧
      C.deposit b (2*w.mass-H.x.v.mass) z := by
  obtain ⟨z,val,u,conv,hit⟩ :=
    fc.sample C.issued.pos nz C.bounded g hg w robust
  obtain ⟨shift,γ,pos,one,le,gap⟩ := slack _ C.issued.rates.pos
  refine ⟨_,val,(Cuisine.Aim T.L.Wide T.L T.a),shift,_,conv,hit.mono ?_⟩
  rintro n ⟨hn,p,hp,sub,mass,fee,q,hq⟩
  obtain ⟨core⟩ := C.issued.yp e hp
  have small := (sub.mass_le l).trans_eq mass
  refine ⟨_,core,T.pairY C.x core,{
    night := C.issued.nightY hp
    whole := ?_
    plays := ⟨_,C.issued.playsY hp C.x core⟩
    pull := C.issued.pullY hp C.x C.y core
    bound := ?_
    carrier := ?_
    coupon := ?_ }⟩
  · intro k
    refine ((C.tundra hp).paid core C.issued.calories (C.issued.brilliance hp) k).trans ?_
    unfold Table.fare
    rw [T.rates.drip_mass p.v.mass,mass]
    rfl
  · intro i j k ω τ _ _ _
    exact (C.spill hp core mass w small τ i ω).1
  · intro i k j l ω σ τ hω hl hk eq
    apply (C.spill hp core mass w small τ i ω).2
    apply C.issued.cap hp C.x C.y C.u core σ τ
    refine ⟨hk, hl, w, sub, ⟨γ,pos,one,le,?_⟩, ?_, rfl⟩
    · rwa [eq, Rat.cast_add, add_sub_cancel_left]
    · intro h hh
      have sw : (ω : Set (Offset S.n K)) ⊆ b := hω
      exact slides h (closure_mono sw hh)
  · obtain ⟨Z,g,hg,e⟩ := C.coupon hp core _ _ q
    exact ⟨Z,g,hg,e.trans hq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen
