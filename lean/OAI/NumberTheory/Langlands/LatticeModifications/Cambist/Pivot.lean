module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Polaris
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Dial

/-!
# Pinning a policy on an accredited head
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Wall AG FieldSetup MGL Filigree
open Supply PIT Cuisine Stereo Mandate Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

lemma north_funded [SpringAPI] : (north l).Funded :=
  Signet.funded_scale (q := 1) (north l) rfl

def DialsBeta (P : Site l y) :=
  ∀ n : P.s.Neutral, P.s.stamps n = Filigree.beta (P.s.rise n)

lemma pin [SpringAPI] {c : Census}
    (m : Threshold) (h : P.Good) (fund : c.Basic)
    (pt : (l.setting Unit).Portrait) (dial : DialsBeta P) :
    ∃ H : Head P, H.Enough c m ∧ Cutglass H.D := by
  have n := h.neutral
  have fit : (north l).Fits (P.s.stamps n) := by rw [dial n]; exact north_fits _
  obtain ⟨d,k,ok⟩ := (h.issue_late fund m north_funded fit).exists
  exact ⟨⟨n,_,k⟩,ok,cutglass_polar pt d⟩

variable {H : Head P}

lemma relay (o : H.rise.Ordinary) (dial : DialsBeta P) (glass : Cutglass H.D) :
    Relay (bank H) where
  ordinary := o
  usable := glass.usable
  stamps := dial _
  fits := by
    change H.D.Fits (P.s.stamps _)
    rw [dial]
    exact glass.fits

section
variable {B : Lounge H.rise} {D : Daylight S} {Y : Set (Root H.rise)}
  {K' : Set S.clock.Color} {mks : Bool → S.FanMap}
  {a A j : ℚ} {τ : ℝ} {L : Layout P}

lemma spectrum_of_radius
    (rad : B.radius D Y K' A)
    (col : ∀ i ∈ P.F, P.t.colors i ∈ K')
    (ha : 0 ≤ A) (b : Bool) :
    Spectrum H.rise B.weave.aperture P.t.sched (P.side b) A := by
  have sub : P.side b ⊆ P.F := by
    cases b
    · exact P.left
    · exact P.right
  intro i
  exact rad.2 _ (col i (sub i.property)) _ _ ⟨Rat.cast_nonneg.mpr ha,le_rfl⟩

lemma policy_signed
    (base : Shelf L j τ)
    (rep : Relay (bank H))
    (ha : 0 < a)
    (hA : a < A)
    (rad : B.radius D Y K' A)
    (col : ∀ i ∈ P.F, P.t.colors i ∈ K')
    (read : B.Ready)
    {r} (ready : B.weave.Ready r)
    (mist : (Filigree.stage H.rise).Mist B.W) :
    ∃ stamp : Bool → B.Seal, (Policy.mk (H := H) L j τ B mks stamp a A).Signed := by
  choose s ok using fun b => read (mks b)
  exact ⟨s,base,ha,hA,rep,ok,⟨r,ready⟩,mist,
    spectrum_of_radius rad col (ha.trans hA).le⟩

end

variable {D : Daylight S} {g : Rise l Unit}
  {δ : Oasis.Dial l (g.y ())}
  {t : Terrain l (fun _ => g.y ())}
  {B : Lounge g} {Y : Set (Root g)}
  {K' : Set S.clock.Color} {a : ℚ}

/-- Pinning for a buyer with static geometry and its planned rates. -/
lemma pinning [SpringAPI] {c : Census} (m : Threshold)
    (fund : c.Basic)
    (pt : (l.setting Unit).Portrait)
    (ad : δ.Open D t)
    (dial : DialsBeta (δ.site t))
    (col : ∀ i ∈ δ.pair.face, t.colors i ∈ K')
    (belt : Belt g K')
    (ha : 0 < a)
    (ha' : a < B.rate D Y K')
    (o : g.Ordinary)
    (fin : Y.Finite)
    (sells : B.Ready)
    {r} (ready : B.weave.Ready r)
    (mist : (Filigree.stage g).Mist B.W)
    (mks : Bool → S.FanMap) :
    ∃ (H : Head (δ.site t)) (L : Layout (δ.site t))
      (A : ℚ) (stamp : Bool → B.Seal),
      H.Enough c m ∧ Cutglass H.D ∧ A < B.rate D Y K' ∧
      (Policy.mk (H := H) L δ.j (δ.hi * δ.j) B mks stamp a A).Signed := by
  obtain ⟨H,en,glass⟩ := pin m ad.good fund pt dial
  obtain ⟨L,shelf⟩ := shelf ad.good ad.aperture ad.clear
    (mul_le_mul_of_nonneg_right ad.ordered (Rat.cast_nonneg.mpr ad.aperture.le))
  obtain ⟨A,aA,below⟩ := exists_between ha'
  have w : A ≤ 8 * B.rate D Y K' := by linarith
  have rad := (B.rate_radius o ready.pos D fin belt).down w
  obtain ⟨stamp,h⟩ := policy_signed (H := H) (mks := mks) shelf (relay o dial glass) ha aA
    rad col sells ready mist
  exact ⟨H,L,A,stamp,en,glass,below,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
