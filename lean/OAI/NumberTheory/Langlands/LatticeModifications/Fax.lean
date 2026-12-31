module

public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessScript
public import OAI.NumberTheory.Langlands.LatticeModifications.BankSpec.Facsimile

/-!
# Physical realization of zip scripts

If a marked frame approximately realizes the trip through depth `t/p`,
then its travel by the prescribed desk matrix realizes the D-step script
at feedback depth `t/q`. Travel need only be known through depth `t`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BankSpec

open FieldSetup Coil _root_.OAI.NumberTheory.Langlands.Witt Fr

variable {p : Nat.Primes} {s : BankSpec}

local notation "R" => FrameC p
local notation "K" => AinfQ p (Cp p)
local notation "P" => (p.val : ℝ)

variable (s) in
abbrev includeFrame : s.Bank K →* s.Bank R :=
  s.map Frame.of

def Matches (t : ℝ) (x y : s.Bank R) : Prop :=
  ∀ l e, Mate t (x l e) (y l e)

def Mimics (t : ℝ) (x y : s.Bank R) : Prop :=
  ∀ l e, Twin t (x l e) (y l e)

def twistDown (σ : Equiv.Perm s.Wire) (D : ℕ) : s.Bank R →* s.Bank R :=
  s.shift (σ ^ D)⁻¹ (Coil.turn p (-D)).toRingHom

lemma twistDown_apply (σ : Equiv.Perm s.Wire) (D : ℕ) (x : s.Bank R) (l e) :
    twistDown σ D x l e = twist p (-D) (x l ((σ^D) e)) := rfl

lemma twistDown_zero (σ : Equiv.Perm s.Wire) (x : s.Bank R) :
    twistDown σ 0 x = x := by
  funext l e; rw [twistDown_apply, Nat.cast_zero, neg_zero, twist_zero, pow_zero]; rfl

lemma twistDown_succ (σ : Equiv.Perm s.Wire) (D : ℕ) (x : s.Bank R) :
    twistDown σ (D+1) x = twistDown σ 1 (twistDown σ D x) := by
  funext l e; rw [twistDown_apply, twistDown_apply, twistDown_apply, Nat.cast_add,
    neg_add_rev, pow_add, twist_add]; rfl

lemma twistDown_include_one (σ : Equiv.Perm s.Wire) (x : s.Bank K) :
    twistDown σ 1 (s.includeFrame x) = s.includeFrame (s.spool σ 1 x) := by
  have e : ((Coil.turn p (-(1:ℕ))).toRingHom).comp Frame.of =
      Frame.of.comp (Laurent.map (AG.pfrobPow _ p.val (-(1:ℕ)))) := by
    ext z
    refine (Coil.turn_of (p := p) (-(1:ℕ)) z).trans ?_
    rw [RingHom.comp_apply, AG.pfrobPow, zpow_neg, zpow_neg, Nat.cast_one, zpow_one, zpow_one]; rfl
  simp only [twistDown, includeFrame, ← shift_one, spool, ← shift_comp, mul_one, one_mul]
  rw [e]

lemma twistDown_include (σ : Equiv.Perm s.Wire) (D : ℕ) (x : s.Bank K) :
    twistDown σ D (s.includeFrame x) = s.includeFrame (s.spool σ D x) := by
  induction D with
  | zero => rw [twistDown_zero, spool_zero]
  | succ _ ih => rw [twistDown_succ, spool_succ, ih, twistDown_include_one]

variable {t : ℝ} {x y z w : s.Bank (FrameC p)}

lemma Matches.refl (x : s.Bank R) : Matches t x x := fun _ _ => .refl _
lemma Mimics.refl (x : s.Bank R) : Mimics t x x := fun _ _ => .refl _

lemma Matches.symm (h : Matches t x y) : Matches t y x := fun l e => (h l e).symm
lemma Mimics.symm (h : Mimics t x y) : Mimics t y x := fun l e => (h l e).symm

lemma Matches.trans (h : Matches t x y) (h' : Matches t y z) : Matches t x z :=
  fun l e => (h l e).trans (h' l e)

lemma Mimics.trans (h : Mimics t x y) (h' : Mimics t y z) : Mimics t x z :=
  fun l e => (h l e).trans (h' l e)

lemma Matches.mono (h : Matches t x y) {t'} (ht : t' ≤ t) : Matches t' x y :=
  fun l e => (h l e).mono ht

lemma Mimics.mono (h : Mimics t x y) {t'} (ht : t' ≤ t) : Mimics t' x y :=
  fun l e => (h l e).mono ht

lemma Mimics.mul (h : Mimics t x y) (h' : Mimics t z w) : Mimics t (x*z) (y*w) :=
  fun l e => (h l e).mul (h' l e)

lemma Mimics.matches' (h : Mimics t x y) : Matches t x y := fun l e => (h l e).mate

lemma mimics_iff :
    Mimics t x y ↔
      s.map (Ideal.Quotient.mk (Fr.ideal p t)) x = s.map (Ideal.Quotient.mk (Fr.ideal p t)) y :=
  ⟨fun h => funext fun l => funext fun e => h l e,
   fun h l e => congrFun (congrFun h l) e⟩

lemma Mimics.twist (h : Mimics t x y) (σ : Equiv.Perm s.Wire) (D : ℕ) :
    Mimics (t / P^D) (twistDown σ D x) (twistDown σ D y) := by
  intro l e
  have ht : t / P^D = P^(-(D:ℤ)) * t := by rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
  simp only [twistDown_apply, twin_iff, twist_apply, ← map_sub, ht, turn_ideal]
  exact twin_iff.mp (h _ _)

lemma Facsimile.of_matches {D} (h : Facsimile D t y z) (hm : Matches t x y) :
    Facsimile D t x z :=
  let ⟨_, h, h'⟩ := h; ⟨_, hm.trans h, h'⟩

/-- Approximate marking equation in split format. -/
def Loop (t : ℝ) (σ : Equiv.Perm s.Wire) (x : s.Bank R) (U : s.Bank K) : Prop :=
  Mimics t (x * s.includeFrame U) (twistDown σ 1 x)

lemma Loop.replay {σ : Equiv.Perm s.Wire} {U : s.Bank K} (h : Loop (t / P) σ x U)
    (ht : 0 ≤ t) (D : ℕ) (Y : s.Bank K) :
    Mimics (t / P^D)
      (x * s.includeFrame ((fun b => U * s.spool σ 1 b)^[D] Y))
      (twistDown σ D (x * s.includeFrame Y)) := by
  have hp : 1 < P := by exact_mod_cast p.property.one_lt
  induction D with
  | zero => rw [twistDown_zero]; exact Mimics.refl _
  | succ D ih =>
    rw [Function.iterate_succ_apply', map_mul, ← mul_assoc, ← twistDown_include_one,
      twistDown_succ _ D]

    have hd : t / P^(D+1) ≤ t / P :=
      div_le_div_of_nonneg_left ht (by positivity) (le_self_pow₀ hp.le (by omega))
    refine ((Mimics.mono h hd).mul (Mimics.refl _)).trans ?_
    rw [← map_mul, pow_add, show t / (P^D * P^1) = t / P^D / P^1 by
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]]
    exact ih.twist _ _

lemma Loop.facsimile {σ : Equiv.Perm s.Wire} {U : s.Bank K} (h : Loop (t / P) σ x U)
    (ht : 0 ≤ t) {D : ℕ} (hD : σ ^ D = 1)
    (Y : s.Bank K) (hm : Matches t y (x * s.includeFrame Y)) :
    Facsimile D t y (s.includeFrame (s.turn σ D U Y)) := by
  have g : Mimics (t / P^D)
      (x * s.includeFrame Y * s.includeFrame (s.turn σ D U Y))
      (twistDown σ D (x * s.includeFrame Y)) := by
    rw [turn, mul_assoc, ← map_mul, mul_inv_cancel_left]
    exact h.replay ht _ _
  refine ⟨_, hm, fun l e => ?_⟩
  have k := g l e
  rw [twistDown_apply, hD] at k
  exact k

end OAI.NumberTheory.Langlands.LatticeModifications.BankSpec

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

open FieldSetup Coil _root_.OAI.NumberTheory.Langlands.Witt BankSpec Profile

variable {n : ℕ} {E : Type} {P : Profile n E} {p : Nat.Primes}
  {D : Tags P (AinfC p) (FrameC p)}

local notation "K" => AinfQ p (Cp p)
local notation "dataR(" x ")" =>
  VertexData.map (algebraMap (AinfC p) (FrameC p)) (Framed.data x)

/-- Through-depth requirements at a desk. Compare physical
vertex data to geometry vertex data, the latter traversed with p tag. -/
structure Sound (x : D.Framed) (t : ℝ) (v : P.VertexData K) {b} (d : P.Desk b) : Prop where
  trip : Mimics (t / p.val)
    (P.tripBank dataR(x) D.z b)
    ((P.spec b).includeFrame (P.tripBank v (fun _ => Laurent.pu ..) b))
  travel : Mimics t
    (P.travelBank dataR(x) D.z d)
    ((P.spec b).includeFrame (P.travelBank v (fun _ => Laurent.pu ..) d))

variable {x : D.Framed} {t : ℝ} {v : P.VertexData (AinfQ p (Cp p))}
  {b : Option P.Aux} {d : P.Desk b}

lemma Sound.loop (h : x.Sound t v d) (hF : D.frob = Frame.frob.toRingHom) :
    Loop (t / p.val) (P.wind D.perm b) (P.fromZero b (D.F x.close))
      (P.tripBank v (fun _ => Laurent.pu ..) b) := by
  refine ((Mimics.refl _).mul h.trip.symm).trans ?_
  have fw : (P.spec b).shift (P.wind D.perm b) D.frob (P.fromZero b x.close) =
      P.fromZero b (D.F x.close) := P.shift_fromZero ..
  rw [Profile.tripBank, ← map_mul, ← (show x.close = _ * (dataR(x)).trip D.z from x.lang),
    ← fw, twistDown, ← shift_comp, pow_one,
    inv_mul_cancel, hF, Coil.turn, Nat.cast_one, zpow_neg, zpow_one]
  have e : ((Frame.frob⁻¹).toRingHom).comp Frame.frob.toRingHom =
      RingHom.id (FrameC p) := RingHom.ext fun z => Frame.frob.symm_apply_apply z
  rw [e]
  exact Mimics.refl _

lemma Sound.facsimile_more (h : x.Sound t v d) (hF : D.frob = Frame.frob.toRingHom)
    (ht : 0 ≤ t) {L : ℕ} (hL : (D.perm : Equiv.Perm E) ^ L = 1)
    {z : (P.spec b).Bank (FrameC p)} (m : (P.spec b).Bank K)
    (hm : Matches t z (x.bank d * (P.spec b).includeFrame m)) :
    Facsimile L t z ((P.spec b).includeFrame (P.transcript D.perm L v d m)) := by
  apply (h.loop hF).facsimile ht (P.wind_pow _ _ _ hL)
  rw [map_mul, ← mul_assoc]
  rw [bank_eq] at hm
  exact hm.trans ((((Mimics.refl _).mul h.travel).mul (Mimics.refl _)).matches')

lemma Sound.facsimile (h : x.Sound t v d) (hF : D.frob = Frame.frob.toRingHom)
    (ht : 0 ≤ t) {L : ℕ} (hL : (D.perm : Equiv.Perm E) ^ L = 1) :
    Facsimile L t (x.bank d) ((P.spec b).includeFrame (P.script D.perm L v d)) := by
  rw [← transcript_one]
  apply h.facsimile_more hF ht hL
  rw [map_one, mul_one]; exact Matches.refl _

/-- A uniform criterion for every desk. -/
lemma sound_of_uniform (ht : 0 ≤ t)
    (hv : VertexData.map (Ideal.Quotient.mk (Fr.ideal p t)) dataR(x) =
      VertexData.map (Ideal.Quotient.mk (Fr.ideal p t)) (VertexData.map Frame.of v))
    (hz : ∀ i, (D.z i).val - (p.val : FrameC p) ∈ Fr.ideal p t)
    (d : P.Desk b) : x.Sound t v d := by
  let f := Ideal.Quotient.mk (Fr.ideal p t)
  have h : ∀ i, Units.map f.toMonoidHom (D.z i) =
      Units.map f.toMonoidHom
        (Units.map Frame.of.toMonoidHom (Laurent.pu ..)) := by
    intro i
    apply Units.ext
    change f (D.z i) = f (Frame.of (p.val : K))
    rw [map_natCast]
    exact Ideal.Quotient.eq.mpr (hz i)
  constructor
  · refine Mimics.mono (t := t) ?_ (div_le_self ht (by exact_mod_cast p.property.one_lt.le))
    rw [mimics_iff, includeFrame, map_tripBank, map_tripBank _ Frame.of, map_tripBank, hv]
    exact congrArg (fun z => P.tripBank _ z b) (funext h)
  · rw [mimics_iff, includeFrame, map_travelBank, map_travelBank _ Frame.of, map_travelBank, hv]
    exact congrArg (fun z => P.travelBank _ z d) (funext h)

end OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed
