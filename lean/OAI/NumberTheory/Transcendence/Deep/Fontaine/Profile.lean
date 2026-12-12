module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

namespace RingProfile

open Arith.Local
universe u v

section

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [FontaineBase p R]
local notation "Ai" => Ainf p R
local notation "Hat" => PadicFinish p R

structure Theta : Prop where
  a_complete : Whole (p : Ai)
  hat : AdicOf (p : R) (PadicFinish.of p R)
  red (x : Ai) :
    Red.of p Hat (Ainf.θ x) =
      Red.map p (PadicFinish.of p R) (Tilt.atN 0 (Ainf.red x))
  unique (f : Ai →+* Hat) :
    (∀ x, Red.of p Hat (f x) = Red.of p Hat (Ainf.θ x)) → f = Ainf.θ
  surj : Function.Surjective (Ainf.θ : Ai →+* Hat)
  ker (e : Cyclo p R) (x : Ai) : Ainf.θ x = 0 ↔ Ainf.ξ e ∣ x
  eps (e : Cyclo p R) (n : ℕ) :
    Ainf.θ (Ainf.ε e n) = PadicFinish.of p R (e.z n)
  reduce_mod (n : ℕ) :
    (∀ x, PadicFinish.mod p n R (PadicFinish.of p R x) = Red.of (p^n) R x) ∧
    (∀ x : Ai, Ainf.θmod n x = PadicFinish.mod p n R (Ainf.θ x))
  reduce (x : Ai) : Ainf.θ₀ x = Tilt.atN 0 (Ainf.red x)
  full (w : Whole (p : R)) (x : Ai) :
    PadicFinish.of p R (Ainf.full w x) = Ainf.θ x

local notation "E" => PD p R
local notation "Fil" => PD.fil p R
local notation "D" => PD.dp p R
local notation "DJ" => PD.dpJ p R

/-- The envelope universal property at finite exponent n: p^n = 0
and freely adjoining divided powers for ξ of orders < L (higher
ones killed). Inverse limit rings as well (N = ⊤). -/
structure Envelope (e : Cyclo p R) (L : ℕ∞) : Prop where
  killed (n : ℕ) : (p : E L n)^n = 0
  xi (N) : PD.of L N (Ainf.ξ e) ∈ Fil L N 1
  vanish (N) (i : ℕ) : L ≤ i → (D L N).dpow i (PD.of L N (Ainf.ξ e)) = 0
  universal (n : ℕ) {S : Type v} [CommRing S] {I : Ideal S}
      (δ : DividedPowers I) (f : Ai →+* S) :
    (p : S)^n = 0 →
    f (Ainf.ξ e) ∈ I →
    (∀ i : ℕ, L ≤ i → δ.dpow i (f (Ainf.ξ e)) = 0) →
    ∃! g : E L n →+* S, g.comp (PD.of L n) = f ∧ (D L n).IsDPMorphism δ g
  -- Transition maps integrate with this property:
  lower {L' N N'} (hl : L' ≤ L) (hn : N' ≤ N) :
    (∀ x : Ai, PD.lower hl hn (PD.of L N x) = PD.of L' N' x) ∧
      (D L N).IsDPMorphism (D L' N') (PD.lower hl hn)
  lower_lower {L' L'' N N' N''}
      (hl : L' ≤ L) (hn : N' ≤ N) (hl' : L'' ≤ L') (hn' : N'' ≤ N') (x : E L N) :
    PD.lower hl' hn' (PD.lower hl hn x) = PD.lower (hl'.trans hl) (hn'.trans hn) x
  complete : Whole (p : E L ⊤)
  proj (n : ℕ) :
    Function.Surjective (PD.proj n : E L ⊤ →+* E L n) ∧
    (∀ x : E L ⊤, PD.proj n x = 0 ↔ (p : E L ⊤)^n ∣ x)
  limit (x : ∀ n : ℕ, E L n)
      (h : ∀ n : ℕ, PD.lower le_rfl (by exact_mod_cast Nat.le_succ n) (x (n+1)) = x n) :
    ∃! y, ∀ n, PD.proj n y = x n
  tau {N} {k : ℕ} (hk : N ≤ (k : ℕ∞)) (x : Ai) :
    PD.tau L hk (Ainf.θ₀ x) = PD.of L N x ^ (p^k)
  gamma (N i) : (D L N).dpow i (PD.of L N (Ainf.ξ e)) = PD.γ L N e i
  fil (n i : ℕ) : Fil L n i = Ideal.span (PD.γ L n e '' Set.Ici i)
  fil_complete (i) (x : E L ⊤) :
    x ∈ Fil L ⊤ i ↔ ∀ n : ℕ, PD.proj n x ∈ Fil L n i
  trunc {N} {k : ℕ} (hk : (k : ℕ∞) ≤ L) :
    Function.Surjective (PD.lower hk le_rfl : E L N →+* E k N) ∧
    (∀ x : E L N, PD.lower hk le_rfl x = 0 ↔ x ∈ Fil L N k)

structure EnvelopeExtras : Prop where
  theta {L} (hl : 0 < L) :
    (∀ x : Ai, PD.θ hl (PD.of L ⊤ x) = Ainf.θ x) ∧
    Function.Surjective (PD.θ hl : E L ⊤ →+* Hat) ∧
    (∀ x : E L ⊤, PD.θ hl x = 0 ↔ x ∈ Fil L ⊤ 1)
  theta_mod {L} (hl : 0 < L) (n : ℕ) :
    (∀ x : Ai, PD.θmod hl n (PD.of L n x) = Ainf.θmod n x) ∧
    Function.Surjective (PD.θmod hl n : E L n →+* Red (p^n) R) ∧
    (∀ x : E L n, PD.θmod hl n x = 0 ↔ x ∈ Fil L n 1)
  theta_red {L N} (hl : 0 < L) (hn : 0 < N) :
    (∀ x : Ai, PD.θ₀ hl hn (PD.of L N x) = Ainf.θ₀ x) ∧
    Function.Surjective (PD.θ₀ hl hn : E L N →+* Red p R) ∧
    (∀ x : E L N, PD.θ₀ hl hn x = 0 ↔ x ∈ PD.J p R L N)
  J (L N) :
    (∀ x, x ∈ PD.J p R L N ↔ ∃ y ∈ Fil L N 1, (p : E L N) ∣ x - y) ∧
    (∀ x ∈ Fil L N 1, ∀ i, (D L N).dpow i x = (DJ L N).dpow i x) ∧
    (∀ i, (DJ L N).dpow i p = algebraMap ℤ_[p] _ (DivSeq.Model.pDP p i))
  map (L N) {S : Type v} [CommRing S] [FontaineBase p S] (f : R →+* S) :
    PD.Over (Ainf.map p f) (PD.map p L N f)
  phi (N) : PD.Over Ainf.φ.toRingHom (PD.φ : E ⊤ N →+* E ⊤ N)
  unique {L L' N N'} {S : Type v} [CommRing S] [FontaineBase p S]
      {f : Ai →+* Ainf p S} {g g' : E L N →+* PD p S L' N'} :
    PD.Over f g → PD.Over f g' → g = g'
  log (L N) (x : E L N) (n : ℕ) :
    (p : E L N)^n ∣ PD.log x - pmLog (D L N) (p^n) (x - 1)
  t (L N) (e : Cyclo p R) : PD.t L N e = PD.log (PD.of L N (Ainf.ε e 0))

local notation "Plus" => BPos p R

structure DeRham : Prop where
  invert : Inversion (p : Ai) (Invert.of p Ai)
  adic (e : Cyclo p R) :
    AdicOf (Invert.of p _ (Ainf.ξ e)) BPos.inc
  of_ai (x : Ai) : BPos.inc (Invert.of p _ x) = BPos.of x
  of_zp (x : ℤ_[p]) :
    BPos.of (algebraMap ℤ_[p] Ai x) = algebraMap ℚ_[p] Plus (algebraMap ℤ_[p] ℚ_[p] x)
  tower : IsScalarTower ℤ_[p] ℚ_[p] Plus
  map {S : Type v} [CommRing S] [FontaineBase p S] (f : R →+* S) (x : Ai) :
    BPos.map p f (BPos.of x) = BPos.of (Ainf.map p f x)
  fil (e : Cyclo p R) (n) (x : Plus) :
    x ∈ BPos.fil p R n ↔ BPos.of (Ainf.ξ e) ^ n ∣ x
  invert_hat : Inversion (p : Hat) (Invert.of p Hat)
  theta (x : Ai) :
    BPos.theta (BPos.of x) = Invert.of p Hat (Ainf.θ x)

local notation "C" => BT p R

structure BTruncated : Prop where
  inversion (L) : Inversion (p : E L ⊤) BT.inc.toRingHom
  injective (L) : Function.Injective (BT.inc : E L ⊤ →ₐ[ℤ_[p]] C L)
  tower (L) : IsScalarTower ℤ_[p] ℚ_[p] (C L)
  lower {L L'} (h : L' ≤ L) (x : E L ⊤) :
    BT.lower h (BT.inc x) = BT.inc (PD.lower h le_rfl x)
  map (L) {S : Type v} [CommRing S] [FontaineBase p S] (f : R →+* S) (x : E L ⊤) :
    BT.map p L f (BT.inc x) = BT.inc (PD.map p L ⊤ f x)
  phi (x : E ⊤ ⊤) : BT.φ (BT.inc x) = BT.inc (PD.φ x)
  of_ai (L) (x : Ai) : BT.inc (PD.of L ⊤ x) = BT.of L x
  t (L) (e : Cyclo p R) : BT.inc (PD.t L ⊤ e) = BT.t e L
  fil (L i) (x : E L ⊤) :
    BT.inc x ∈ BT.fil p R L i ↔ x ∈ Fil L ⊤ i
  theta {L} (hl : 0 < L) (x : E L ⊤) :
    BT.theta hl (BT.inc x) = Invert.of p Hat (PD.θ hl x)

structure Embedding : Prop where
  proj (n : ℕ) :
    (∀ x : Ai, BPos.proj n (BPos.of x) = BT.of n x) ∧
    Function.Surjective (BPos.proj n : Plus →ₐ[ℚ_[p]] C n) ∧
    (∀ x : Plus, BPos.proj n x = 0 ↔ x ∈ BPos.fil p R n)
  embed : Function.Injective (BT.pos : C ⊤ →ₐ[ℚ_[p]] Plus)
  of_ai (x : Ai) : BT.pos (BT.of ⊤ x) = BPos.of x
  strict (i) (x : C ⊤) :
    BT.pos x ∈ BPos.fil p R i ↔ x ∈ BT.fil p R ⊤ i
  unique (f : C ⊤ →+* Plus) (base : ∀ x, f (BT.of ⊤ x) = BPos.of x)
      (filtered : ∀ i, ∀ x ∈ BT.fil p R ⊤ i, f x ∈ BPos.fil p R i)
      (x : C ⊤) : f x = BT.pos x
  compatible (n : ℕ) (x : C ⊤) :
    BPos.proj n (BT.pos x) = BT.lower le_top x
  t (e : Cyclo p R) : BT.pos (BT.t e ⊤) = BPos.t e

end

section

variable (p : ℕ) [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "Q" => Qpbar p

structure AbsolutePlus : Prop where
  base : FontaineBase p O
  complete : Whole (p : O)
  primitive (e : Cyclo p O) (n : ℕ) : IsPrimitiveRoot (e.z n : ℂ_[p]) (p^n)
  residue (x : Ainf p O) : BDPlus.θ p (BPos.of x) = Ainf.full complete x
  xi_trait (e : Cyclo p O) :
    Trait (BPos.of (Ainf.ξ e)) (BDPlus.θ p).toRingHom
  t_trait (e : Cyclo p O) :
    Trait (BPos.t e) (BDPlus.θ p).toRingHom
  domain : IsDomain (BDPlus p)
  dvr : IsDiscreteValuationRing (BDPlus p)
  tower : IsScalarTower ℚ_[p] Q (BDPlus p)
  scalar (f : Q →ₐ[ℚ_[p]] BDPlus p) :
    (∀ x, BDPlus.θ p (f x) = algebraMap Q ℂ_[p] x) ↔
      ∀ x, f x = algebraMap Q (BDPlus p) x

structure AbsoluteBD : Prop where
  fraction : IsFractionRing (BDPlus p) (BD p)
  tower : IsScalarTower ℚ_[p] Q (BD p)
  tower_int : IsScalarTower ℤ_[p] ℚ_[p] (BD p)
  inc (x : BDPlus p) : BD.inc p x = algebraMap (BDPlus p) (BD p) x
  t (e : Cyclo p O) : BD.inc p (BPos.t e) = BD.t e
  fil (e : Cyclo p O) (i : ℤ) (x : BD p) :
    x ∈ BD.fil p i ↔ ∃ a, x = BD.t e ^ i * BD.inc p a
  sep (x : BD p) : (∀ i, x ∈ BD.fil p i) → x = 0

open scoped BDModel

structure MatchMathlib : Prop where
  theta (w : Whole (p : O)) (x : Ainf p O) :
    Ainf.full w x = WittVector.fontaineTheta O p (Ainf.mathlib x)
  plus (x : Ainf p O) :
    BDModel.plusIso (BPos.of x) = BDModel.plusOf x
  bd (x : BDPlus p) :
    BDModel.iso (BD.inc p x) = BDModel.inc (BDModel.plusIso x)

structure AbsoluteBC : Prop where
  inversion (e : Cyclo p O) : Inversion (BT.t e ⊤) BC.inc.toRingHom
  coe (x : BT p O ⊤) :
    (BC.inc x : BD p) = BT.toBD p x ∧ BT.toBD p x = BD.inc p (BT.pos x)
  phi (x : BT p O ⊤) :
    BC.φ (BC.inc x) = BC.inc (BT.φ x)

structure Action (g : GQp p) : Prop where
  continuous : Continuous (fun x : ℂ_[p] => g • x)
  on_Q (x : Q) : algebraMap Q ℂ_[p] (g x) = g • algebraMap Q ℂ_[p] x
  int (x : O) : (galInt g x : ℂ_[p]) = g • (x : ℂ_[p])
  plus (x : BDPlus p) : BDPlus.act g x = BPos.map p (galInt g) x
  bd (x : BDPlus p) : BD.act g (BD.inc p x) = BD.inc p (BDPlus.act g x)
  scalar (x : Q) :
    BD.act g (algebraMap Q (BD p) x) = algebraMap Q (BD p) (g x)
  bt (L) (x : BT p O L) : BT.act g x = BT.map p L (galInt g) x
  bc (x : BC p) : (BC.act g x : BD p) = BD.act g x
  bc_inc (x : BT p O ⊤) : BC.act g (BC.inc x) = BC.inc (BT.act g x)

end

/-! ## Proofs and statements collecting everything -/

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [FontaineBase p R]

private theorem envelope (e : Cyclo p R) (L : ℕ∞) : Envelope.{u, v} p R e L where
  killed := PD.killed p R L
  xi N := PD.of_ξ L N e
  vanish N i h := (PD.dp_ξ L N e i).trans (PD.γ_vanish L N e h)
  universal n S _ I δ f hkill hxi hv := by
    obtain ⟨g, hg, hd⟩ := PD.lift e δ hkill f hxi hv
    have hw : Whole (p : S) := Whole.of_nilpotent ⟨n, hkill⟩
    exact ⟨g, ⟨RingHom.ext hg, hd⟩, fun g' h' =>
      RingHom.ext (PD.ext_dp hw h'.2 hd fun x =>
        (DFunLike.congr_fun h'.1 x).trans (hg x).symm)⟩
  lower hl hn := ⟨PD.lower_of hl hn, PD.lower_dp hl hn⟩
  lower_lower hl hn hl' hn' := PD.lower_lower hl hn hl' hn'
  complete := PD.whole ..
  proj n := ⟨PD.proj_surj n, fun x => PD.proj_zero x⟩
  limit x h := by
    obtain ⟨y, hy⟩ := PD.proj_limit x h
    exact ⟨y, hy, fun y' h' => PD.proj_ext fun n => (h' n).trans (hy n).symm⟩
  tau hk := PD.tau_of L hk
  gamma N := PD.dp_ξ L N e
  fil n := PD.fil_span e (Or.inr (by simp))
  fil_complete _ _ := ⟨fun h _ => PD.lower_fil _ _ h, PD.fil_limit⟩
  trunc hk := ⟨PD.lower_surj _ _, PD.ker_len hk⟩

private theorem envelopeExtras : EnvelopeExtras.{u, v} p R where
  theta h := ⟨PD.θ_of h, PD.θ_surj h, PD.θ_zero h⟩
  theta_mod h n := ⟨PD.θmod_of h n, PD.θmod_surj h n, PD.θmod_zero h n⟩
  theta_red h hn := ⟨PD.θ₀_of h hn, PD.θ₀_surj h hn, PD.θ₀_zero h hn⟩
  J L N := ⟨PD.J_decomp, fun _ => PD.dp_eq L N, PD.dpJ_p p R L N⟩
  map L N _ _ _ f := PD.map_over p L N f
  phi _ := PD.φ_over
  unique hg hg' := RingHom.ext (hg.unique hg' fun _ => rfl)
  log _ _ := PD.log_spec
  t := PD.t_eq_log

private theorem deRham : DeRham.{u, v} p R where
  invert := Invert.inversion ..
  adic := BPos.adic
  of_ai := BPos.inc_of
  of_zp x := (BPos.of_zp x).trans (IsScalarTower.algebraMap_apply ..)
  tower := inferInstance
  map f := BPos.map_of f
  fil := BPos.mem_fil
  invert_hat := Invert.inversion ..
  theta := BPos.theta_of

private theorem bTruncated : BTruncated.{u, v} p R where
  inversion _ := BT.inversion
  injective _ := BT.inj
  tower _ := inferInstance
  lower := BT.lower_inc
  map L _ _ _ f := BT.map_inc p L f
  phi := BT.φ_inc
  of_ai _ := BT.inc_of
  t _ := BT.inc_t
  fil _ := BT.inc_fil
  theta := BT.theta_inc

private theorem unique (f : BT p R ⊤ →+* BPos p R)
    (base : ∀ x, f (BT.of ⊤ x) = BPos.of x)
    (filtered : ∀ i, ∀ x ∈ BT.fil p R ⊤ i, f x ∈ BPos.fil p R i)
    (x) : f x = BT.pos x := by
  refine BPos.proj_ext fun n => ?_
  let q := (BT.proj n : BT p R ⊤ →ₐ[ℚ_[p]] _).toRingHom
  let r := (BPos.proj n : BPos p R →ₐ[ℚ_[p]] _).toRingHom
  have hk : RingHom.ker q ≤ RingHom.ker (r.comp f) := fun y hy =>
    (BPos.proj_zero ..).mpr (filtered _ _ ((BT.mem_fil le_top _).mpr hy))
  let g := q.liftOfSurjective (BT.lower_surj _) ⟨_, hk⟩
  have hg (y) : g (BT.lower le_top y) = BPos.proj n (f y) :=
    q.liftOfSurjective_comp_apply _ ⟨_, hk⟩ _
  have hb (a) : g (BT.of n a) = r (BPos.of a) := by
    rw [← BT.lower_of le_top, hg, base]
    rfl
  rw [← hg, ← BT.proj_pos]
  exact BPos.proj_ext_of g r hb _

theorem ladder :
    Theta p R ∧
    (∀ e L, Envelope.{u, v} p R e L) ∧
    EnvelopeExtras.{u, v} p R ∧
    DeRham.{u, v} p R ∧
    BTruncated.{u, v} p R ∧
    Embedding p R := by
  refine ⟨?_, envelope p R, envelopeExtras p R, deRham p R, bTruncated p R, ?_⟩
  · exact {
      a_complete := Ainf.whole ..
      hat := PadicFinish.adicOf ..
      red := Ainf.mod_θ
      unique _ h := RingHom.ext (Ainf.ext (PadicFinish.whole ..) fun _ => h _)
      surj := Ainf.θ_surj
      ker := Ainf.θ_zero
      eps := Ainf.θ_ε
      reduce_mod n := ⟨PadicFinish.mod_of n, Ainf.θmod_eq n⟩
      reduce := Ainf.θ₀_red
      full := Ainf.of_full
    }
  · exact {
      proj n := ⟨BPos.proj_of n, BPos.proj_surj n, BPos.proj_zero n⟩
      embed := BT.pos_injective
      of_ai := BT.pos_of
      strict := BT.pos_fil
      unique := unique p R
      compatible := BT.proj_pos
      t := BPos.pos_t
    }

private theorem absolutePlus : AbsolutePlus p where
  base := inferInstance
  complete := PA.whole_int p _
  primitive := Cyclo.primitive_coe
  residue := BDPlus.θ_of
  xi_trait e := (BDPlus.ξ_def e ▸ BDPlus.trait e)
  t_trait := BD.t_parameter
  domain := inferInstance
  dvr := inferInstance
  tower := inferInstance
  scalar f := by
    refine ⟨fun h => ?_, fun h x => by rw [h, AlgHom.commutes]⟩
    let g := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) (BDPlus p)
    suffices f = g from DFunLike.congr_fun this
    let e := FontaineBase.root p (integers ℂ_[p])
    apply (BPos.ξ_whole e).ext_sep
    intro x
    rw [← BDPlus.ξ_def]
    apply (BDPlus.θ_zero e _).mp
    change BDPlus.θ p (f x - algebraMap _ _ x) = 0
    rw [map_sub, h, AlgHom.commutes, sub_self]

open scoped BDModel in
theorem absolute :
    AbsolutePlus p ∧
    AbsoluteBD p ∧
    MatchMathlib p ∧
    AbsoluteBC p ∧
    (∀ g, Action p g) := by
  refine ⟨absolutePlus p, ?_, ?_, ?_, fun g => ?_⟩
  · exact {
      fraction := inferInstance
      tower := inferInstance
      tower_int := inferInstance
      inc := BD.inc_apply
      t := BD.inc_t
      fil := BD.mem_fil_t
      sep _ := BD.sep
    }
  · exact ⟨fun w => Ainf.full_mathlib w, BDModel.plusIso_of, BDModel.iso_inc⟩
  · exact {
      inversion := BC.inversion
      coe x := ⟨BC.coe_inc x, BT.toBD_def x⟩
      phi := BC.φ_inc
    }
  · exact {
      continuous := continuous_const_smul _
      on_Q := algebraMap_gqp_apply g
      int := galInt_coe g
      plus := BDPlus.act_def g
      bd := BD.act_inc g
      scalar := BD.act_alg g
      bt _ := BT.act_def g
      bc := BC.coe_act g
      bc_inc := BC.act_inc g
    }

end RingProfile
end
end OAI.NumberTheory.Transcendence.Deep
