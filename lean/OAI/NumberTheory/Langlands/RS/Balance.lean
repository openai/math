module

public import OAI.NumberTheory.Langlands.RS.WeakTop
public import OAI.NumberTheory.Langlands.RS.LowerTests
public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.RS.Automorphic
public import OAI.NumberTheory.Langlands.RS.SphericalPacket
import OAI.NumberTheory.Langlands.RS.SelfCoupling
import OAI.NumberTheory.Langlands.Tilde
import OAI.NumberTheory.Langlands.RS.Orthogonal
import OAI.NumberTheory.Langlands.PlacesLocal
import OAI.NumberTheory.Langlands.UltraSB
import OAI.NumberTheory.Langlands.IsLocalSB.SB
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
Completing the coupling for balanced pairs of automorphic realizations.
We obtain weak FE and also pole bounds in equal rank.

The common global input `CuspPackets` says we have, for each cusp, an automorphic
realization with `Cusp` properties (notably a nonvanishing Whittaker functional).
Base case: pair two of these. Padding step: the second one will be replaced by
an Eisenstein packet (also with a nonvanishing Whittaker functional).
For each such realization, local Whittaker uniqueness is also required.
-/

@[expose] public section

open Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

open MGL

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}

theorem Balanced.neZero_rank (b : Balanced) (m : ℕ) [NeZero m] : NeZero (b.rank m) := by
  cases b <;> simp only [rank] <;> infer_instance

structure Standard (ψ : AddCharacter (Adele F)) : Prop where
  isGlobal : ψ.IsGlobal
  loc (v) : ψ.loc v = stdCharacter v.Comp
  nontrivial (v) : ψ.loc v ≠ 1
  spherical : SphericalChars ψ.loc
  fourier {m : ℕ} (Φ : ∀ v : Place F, (Fin m → v.Comp) → ℂ) :
    IsPureSB Φ → IsPureSB (fun v => (ψ.loc v).fourierVec (Φ v))

def Family.UniqueWh (A : Family n F) : Prop :=
  ∀ (v : Place F) (η : AddCharacter v.Comp), η ≠ 1 → (A v).WhUnique η

variable (F) in
structure CuspPackets : Prop where
  spherical {n : ℕ} [NeZero n] (π : UCusp F n) : π.loc.SphericalAE
  packet {n : ℕ} [NeZero n] (π : UCusp F n) {ψ : AddCharacter (Adele F)} :
    ψ.IsGlobal → ∃ (r : Automorphic π.loc.toFamily) (c : ℂ), r.Cusp ψ c ∧
      ∃ f : CuspRealization π.rep,
        (∀ x, ∃ y, r x = f.form y) ∧ ∀ y, SplitEigen c (f.form y)
  wh {n : ℕ} [NeZero n] (π : UCusp F n) : π.loc.toFamily.UniqueWh

private lemma pure_exists (F : Type) [Field F] [NumberField F] (n : ℕ) :
    ∃ Φ : ∀ v : Place F, (Fin n → v.Comp) → ℂ, IsPureSB Φ := by
  let T (v : FinPlace F) := {y : Fin n → v.toPlace.Comp | ∀ i, y i ∈ v.toPlace.ring}
  let Φ : ∀ v : Place F, (Fin n → v.Comp) → ℂ
    | .infinite _ => 0
    | .finite v => (T v).indicator 1
  refine ⟨Φ, ?_, Place.eventually_iff_finite.mpr (.of_forall (fun _ => rfl))⟩
  rintro (v|v)
  · refine .indicator (s := T v) ?_ (isCompact_pi_infinite (fun _ => integers.isCompact v.Comp)) 1
    simp only [T, Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => v.toPlace.isOpen_ring.preimage (continuous_apply i))
  · exact .zero

private lemma assemble {α : Type} {f : Filter α} [f.NeBot]
    {P : α → Prop} {B : Prop} {Q : ℂ → Prop}
    (h : ∀ s, ∀ᶠ a in f, P a ∧ (B → Q s)) :
    (∀ᶠ a in f, P a) ∧ (B → ∀ s, Q s) := by
  refine ⟨(h 0).mono fun _ h => h.1, fun hb s => ?_⟩
  obtain ⟨_, -, h⟩ := (h s).exists
  exact h hb

namespace CuspPackets

open Extensions

variable [IntegralFactorization F] [HaveGlobalFE F] [HaveMirabolic F]
  [Satake.Unramified] [Satake.Law]
  (h : CuspPackets F)
  {ψ : AddCharacter (Adele F)} (hψ : Standard ψ)
include h hψ

/-- Coupling with a second automorphic realization. -/
theorem balance {b : Balanced} [NeZero m] (π : UCusp F (b.rank m))
    {p : Automorphic π.loc.toFamily} {c : ℂ} (hp : p.Cusp ψ c)
    {A : Family m F} {r : Automorphic A} {d : ℂ} (hr : r.Ready ψ⁻¹ d)
    (hu : A.UniqueWh) {R : RootSeq F} (he : A.HasEigen R)
    {D : Datum F} (hd : D.WithRoots (satakeSeq π.loc) R)
    (ht : ∀ v, PairTest b (stdCharacter v.Comp) (π.loc.toFamily v) (A v)
      (D.fwd.unarch v) (D.gamma v)) :
    D.Good ∧
      (b = .equal → ∀ s : ℂ,
        -1 ≤ D.fwd.L.ord s ∧
        (D.fwd.L.ord s < 0 → (s = -(c+d) ∨ s = 1-(c+d)) ∧
          ∃ x y, residuePair b (p x) (r y) ≠ 0)) := by
  have := b.neZero_rank m
  obtain ⟨x, hx, ⟨l⟩⟩ := hp.factors hψ.isGlobal (fun v => h.wh π v _ (hψ.nontrivial v))
  obtain ⟨y, hy, hl'⟩ := hr.factors hψ.isGlobal.inv (fun v => hu v _ (by
    rw [AddCharacter.inv_loc, Ne, inv_eq_one]
    exact hψ.nontrivial _))
  rw [show ψ⁻¹.loc = ψ.loc⁻¹ from funext (ψ.inv_loc)] at hl'
  obtain ⟨l'⟩ := hl'
  have hs := l.sphericalAE hx (.ofAuto (h.spherical π)) (.of_forall (fun _ => rfl))
  have hs' := l'.sphericalAE hy he (.of_forall (fun _ => rfl))
  obtain ⟨Φ, hΦ⟩ := pure_exists F m
  obtain ⟨h₁, h₂⟩ := hd.matchesAlmost (NeZero.pos _) hs hs' hψ.spherical hΦ (hψ.fourier _ hΦ)
  apply assemble
  intro s
  have htest := l.test l' s (fun _ _ _ _ hw => hw.tilde) hψ.fourier (r.wh_neg _)
    (fun v => by rw [hψ.loc]; exact ht v) hΦ h₁ h₂
  filter_upwards [htest]
  rintro S ⟨x,y,Φ,hΦ,h⟩
  obtain ⟨Z,hZ,hb,hl⟩ := HaveGlobalFE.poles (NeZero.pos _) b hψ.isGlobal
    (p.continuous x) (p.rational x) (hp.cusp x) (hp.good x) (hr.moderate y)
    (hp.eigen x) (hr.eigen y) hΦ
  obtain ⟨he,ho⟩ := h _ hZ
  refine ⟨he, fun h' => ⟨WithTop.coe_le_coe.mp ((hb s).trans (ho h')),fun hs => ?_⟩⟩
  have hn : Z ∉ Mer.Reg s :=
    mt Mer.mem_Reg_iff.mp (not_le.mpr ((ho h').trans_lt (WithTop.coe_lt_coe.mpr hs)))
  obtain ⟨hr,h⟩ := (hl s).mp hn
  exact ⟨h.imp And.left And.left, _, _, hr⟩

theorem baseCase (hf : FactorRules F)
    (ht : ∀ (b : Balanced) (m : ℕ) [NeZero m] (π : UCusp F (b.rank m)) (τ : UCusp F m)
      (v : Place F), PairTest b (stdCharacter v.Comp)
        (π.loc.toFamily v) (τ.loc.toFamily v) ((π.pair τ).unarch v)
        (pairGamma (π.loc v) (τ.loc v))) :
    BaseCase F := by
  intro b m _ π τ
  have := b.neZero_rank m
  obtain ⟨p,c,hp,f,hf',hf₁⟩ := h.packet π hψ.isGlobal
  obtain ⟨r,d,hr,g,hg',hg₁⟩ := h.packet τ hψ.isGlobal.inv
  obtain ⟨he,ho⟩ := h.balance hψ π hp hr.toReady (h.wh τ) (.ofAuto (h.spherical τ))
    (cuspDatum_withRoots hf (h.spherical π) (h.spherical τ)) (ht _ _ _ _)
  refine ⟨he, ?_⟩
  rintro rfl t ht
  refine ⟨(ho rfl t).1,fun hn => ?_⟩
  obtain ⟨hl,x,y,hxy⟩ := (ho rfl t).2 hn
  obtain h₀|h₁ := hl
  · exact absurd (by simpa [hp.re,hr.re] using congrArg Complex.re h₀) ht.ne'
  · have ht : t = 1 := by simpa [hp.re,hr.re] using congrArg Complex.re h₁
    subst t
    have hcd : c+d = 0 := by rw [Complex.ofReal_one] at h₁; linear_combination h₁
    refine ⟨rfl,rfl,UCusp.ext ?_⟩
    obtain ⟨_,hx⟩ := hf' x
    obtain ⟨_,hy⟩ := hg' y
    rw [hx,hy] at hxy
    exact dual_of_residuePair π τ f g ⟨c,d,hcd,hf₁,hg₁⟩ ⟨_,_,hxy⟩

theorem lower [HasFlath] (hu : FiniteUpper F) (hl : LowerTests F) : FiniteLower F where
  pole {n} _ π ht := by
    obtain ⟨p,_,hp,f,hf,-⟩ := h.packet π hψ.isGlobal
    obtain ⟨x,hx,⟨l⟩⟩ := hp.factors hψ.isGlobal (fun v => h.wh π v _ (hψ.nontrivial v))
    obtain ⟨y,hy,hn⟩ := l.exists_ne
    obtain ⟨Φ,hΦ,hΦ'⟩ := hl.row n
    have hc := hu.law π π.dual
    refine l.lower hy hΦ hc.continuation ?_ ?_ ?_
    -- at almost all places
    · have hs := l.sphericalAE hx (.ofAuto (h.spherical π)) hy
      refine matchesAlmost (NeZero.pos _) hs hs.conjugate hψ.spherical hΦ
        (.of_forall (fun S => (hc.continuation.omit S).exists_growth)) ?_
      filter_upwards [h.spherical π, h.spherical π.dual] with v hp hd
      rw [hc.roots v hp hd]
      change _ = (π.satake v).tensor ((π.loc (.finite v)).satake.map conj)
      congr 1
      change (π.base.dual.loc _).satake = _
      rw [π.base.loc_dual]
      exact hp.laws.dual_satake.trans hp.laws.unitary.symm
    -- globally
    · refine hp.self (NeZero.pos _) hψ.isGlobal _ _ hΦ ?_ (by simpa only [hψ.loc] using hΦ')
      have hy : p y ≠ 0 := p.ne_of_wh (ψ := ψ) fun he => hn (congrFun he 1)
      obtain ⟨z,hz⟩ := hf y
      rw [hz] at hy ⊢
      exact residuePair_equal_conj_ne π f (fun h => hy (by rw [h,map_zero]))
    -- at each place
    · intro v
      exact hl.regular π.loc v (ht v) (hψ.loc v ▸ hψ.nontrivial v)
        (by rw [← hψ.loc]; exact l.isWh v) (l.ne v) _ (hΦ.isLocalSB v)

end CuspPackets
end OAI.NumberTheory.Langlands.RS
