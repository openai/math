module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerSearchSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Symbolic
public import OAI.NumberTheory.Transcendence.ACF.Spread
public import OAI.NumberTheory.Transcendence.ACF.Submodule
public import OAI.NumberTheory.Transcendence.Arith.Local.UnramAlgorithm

/-! # Effective transfer of certificates

Given the model, generating cocharacter, and positive exponent B:

* Compute the Galois orbit.
* Describe the certificate condition symbolically, then also
  existence with a given shape (bounds on numbers of vars, degrees etc).
* Search for an admissible shape over ℂ; guaranteed by CertExistence.
* Then this shape works in qbar; can thus find a certificate.
* Transfer that certificate to any Qpbar or Cp.
* Also spread it to residue fields, for sufficiently large p,
  making all coefficients unramified and integral there.

Uses the ACF transfer API.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

open Effective ACF Arith.Local

namespace Search

section
variable [Logic]

local macro "SC " w:ident n:ident g:ident ", " t:term : term =>
  `(ALL ($w:ident : World) ($n:ident : Type) [DecidableEq $n] [Fintype $n]
        [ERep $n] ($g:ident : Scene $w),
    finData $n ⟶ₑ arity $g ⟶ₑ $t)

@[local effect] lemma sd_atGL :
    Can (SC w n Γ,
      ALL (f : Eqn n w.K) (x : GL n w.K),
      sd Γ f ⟶ₑ sd Γ x ⟶ₑ
        sd Γ (atGL f x)) := by
  unfold atGL
  acf_eff

@[local effect] lemma sd_lin :
    Can (SC w n Γ,
      ALL (f : Eqn n w.K) (U : Matrix n n w.K),
      sd Γ f ⟶ₑ sd Γ U ⟶ₑ
        sd Γ (lin f U)) := by
  simp only [lin_apply, entry_apply]
  acf_eff

@[local effect] lemma sd_tangent :
    Can (SC w n Γ, INPUT (a : ℕ),
      ALL (eqns : Fin a → Eqn n w.K),
      sd Γ eqns ⟶ₑ
        sd Γ (tangent eqns)) := by
  eff_intro' w n Γ a eqns
  eff_change sd Γ {U | U ∈ tangent eqns}
  simp only [mem_tangent]
  acf_eff

@[local effect] lemma sd_Cert :
    Can (SC w n Γ, INPUT (r a m : ℕ) (G : Model n) (B d : ℕ) (wt : Fin r → Fin m → ℤ),
      ALL (ν : Fin r → Cochar n w.K) (eqns : Fin a → Eqn n w.K) (χ : Fin m → Eqn n w.K),
      sd Γ ν ⟶ₑ sd Γ eqns ⟶ₑ sd Γ χ ⟶ₑ
        sd Γ (Cert G ν B d wt eqns χ)) := by
  simp only [cert_iff, Stable, Detection, ClosedBrackets, PowersCommute, Detected,
    adj_apply, Char, dsum_apply, weightSum]
  acf_eff

end

attribute [local effect] sd_Cert

variable {r a m : ℕ}

/-! ## Finding witnesses in qbar -/

abbrev Shape (r : ℕ) := Σ m : ℕ, ℕ × ℕ × ℕ × (Fin r → Fin m → ℤ)

def ShapeOK (G : Model n) (l : Fin r → Cochar n qbar) (B : ℕ)
    (s : Shape r) (w : World) : Prop :=
  ∃ eqns : Fin s.2.1 → Eqn n w.K, (∀ i, (eqns i).totalDegree ≤ s.2.2.2.1) ∧
  ∃ χ : Fin s.1 → Eqn n w.K, (∀ i, (χ i).totalDegree ≤ s.2.2.2.1) ∧
    Cert G (fun j ↦ ((l j).1, w.gl (l j).2)) B s.2.2.1 s.2.2.2.2 eqns χ

local macro "SETUP " n:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n],
    finData $n ⟶ₑ $t)

@[local effect] lemma describe_shapeOK [Logic] :
    Can (SETUP n, INPUT (G : Model n) (r : ℕ) (l : Fin r → Cochar n qbar) (B : ℕ) (s : Shape r),
      describe (ShapeOK G l B s)) := by
  unfold ShapeOK
  acf_eff

lemma find_shape [Logic] [Transfer] [CertExistence] :
    Can (SETUP n, INPUT (G : Model n) (r : ℕ) (l : Fin r → Cochar n qbar) (B : ℕ),
      ALL (μ : Cochar n qbar) (_ : Generating G μ) (_ : IsOrbit μ l) (_ : 0 < B),
        FIND s, ShapeOK G l B s World.alg) := by
  eff_intro' n G r l B μ hg hl hB
  eff_obtain s hs : FIND s, ShapeOK G l B s World.complex
  · eff_search
    · obtain ⟨d,a,m,wt,eqns,χ,h⟩ := CertExistence.exists_cert hg hl hB
      let bd (k : ℕ) (f : Fin k → Eqn n ℂ) := Finset.univ.sup (fun i ↦ (f i).totalDegree)
      have le (k : ℕ) (f : Fin k → Eqn n ℂ) (i) : (f i).totalDegree ≤ bd k f :=
        Finset.le_sup (f := fun i ↦ (f i).totalDegree) (Finset.mem_univ i)
      refine ⟨⟨m,a,d,max (bd a eqns) (bd m χ),wt⟩, eqns,
        fun i ↦ le_max_of_le_left (le a eqns i), χ,
        fun i ↦ le_max_of_le_right (le m χ i), ?_⟩
      simp only [World.gl_complex]
      exact h
    · eff
    eff_intro s
    eff_apply can_semi_of_decide
    eff_apply Transfer.decide
    eff
  eff_have hp : describe (ShapeOK G l B s)
  · eff
  eff_use s
  · eff
  · exact (Transfer.alg _ hp.can).mp hs

def WCert (G : Model n) (l : Fin r → Cochar n qbar)
    (B d : ℕ) (wt : Fin r → Fin m → ℤ)
    (eqns : Fin a → Eqn n qbar) (χ : Fin m → Eqn n qbar) (w : World) : Prop :=
  Cert G (fun j ↦ ((l j).1, w.gl (l j).2)) B d wt
    (fun i ↦ ACF.Mv.transcribe w.ι (eqns i)) (fun i ↦ ACF.Mv.transcribe w.ι (χ i))

@[local effect] lemma describe_wCert [Logic] [EnumQbar] :
    Can (SETUP n, INPUT (G : Model n) (r a m : ℕ) (l : Fin r → Cochar n qbar)
        (B d : ℕ) (wt : Fin r → Fin m → ℤ)
        (eqns : Fin a → Eqn n qbar) (χ : Fin m → Eqn n qbar),
      describe (WCert G l B d wt eqns χ)) := by
  unfold WCert
  acf_eff

lemma wCert_emb {K : Type} [Field K] [IsAlgClosed K]
    {G : Model n} {l : Fin r → Cochar n qbar}
    {B d : ℕ} {wt : Fin r → Fin m → ℤ}
    {eqns : Fin a → Eqn n qbar} {χ : Fin m → Eqn n qbar}
    (ι : qbar →+* K) :
    WCert G l B d wt eqns χ (World.emb ι) ↔
      Cert G (fun j ↦ (l j).map ι) B d wt (eqs ι eqns) (eqs ι χ) := by
  simp only [WCert, World.gl_emb]
  simp only [ACF.Mv.transcribe_hom]
  rfl

/-! ## Compatible transcriptions and lifting -/

def Clean (p : Nat.Primes) (x : Qpbar p) : Prop :=
  ‖x‖ ≤ 1 ∧ x ∈ unram p

open Spread

@[local effect] lemma large_clean [UnramAlgorithm] :
    Can (INPUT x : qbar, large (fun p ι ↦ Clean p (ι x))) := by
  eff_intro x
  eff_obtain b hb := UnramAlgorithm.coefficients [x]
  · eff
  eff_use b
  · eff
  · exact fun p hp ι ↦ hb p hp ι x (by simp)

section
open MvPolynomial

def Liftable {I : Type} (f : MvPolynomial I qbar) (p : Nat.Primes) (ι : Emb p) : Prop :=
  ∃ F, map (UR.inc p) F = map ι f ∧
    map (UR.red p) F = ACF.Mv.transcribe (World.residue p ι).ι f

lemma large_liftable [EnumQbar] [UnramAlgorithm] :
    Can (ALL (I : Type) [ERep I], decEqE I ⟶ₑ INPUT f : MvPolynomial I qbar,
      large (Liftable f)) := by
  eff_intro' I f
  eff_apply Spread.mono (fun p ι ↦ ∀ m ∈ f.support, Clean p (ι (coeff m f)))
  · intro p ι h
    classical
    let u (x : qbar) : UR.O p :=
      if hx : Clean p (ι x) then ⟨⟨ι x,hx.2⟩,hx.1⟩ else 0
    have hu (m) (hm : m ∈ f.support) :
        UR.inc p (u (coeff m f)) = ι (coeff m f) := by simp [u, h m hm, UR.inc_apply]
    refine ⟨ACF.Mv.transcribe u f, ?_, ?_⟩
    · rw [← ACF.Mv.transcribe_hom ι]
      simp only [ACF.Mv.transcribe, map_sum, map_monomial]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [hu m hm]
    · simp only [ACF.Mv.transcribe, map_sum, map_monomial]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [← UR.reduce_inc, hu m hm]
  · eff

omit [DecidableEq n] [Fintype n] in
lemma lift_family {f : Fin a → Eqn n qbar} {p : Nat.Primes} {ι : Emb p}
    (hf : ∀ i, Liftable (f i) p ι) :
    ∃ F, eqs (UR.inc p) F = eqs ι f ∧
      eqs (UR.red p) F = fun i ↦ ACF.Mv.transcribe (World.residue p ι).ι (f i) := by
  choose F e e' using hf
  exact ⟨F, funext e, funext e'⟩
end

variable [Logic] [Transfer] [EnumQbar] [UnramAlgorithm]

lemma transfer :
    Can (SETUP n, INPUT (G : Model n) (r a m : ℕ) (l : Fin r → Cochar n qbar)
        (B d : ℕ) (wt : Fin r → Fin m → ℤ)
        (eqns : Fin a → Eqn n qbar) (χ : Fin m → Eqn n qbar),
      ALL (μ : Cochar n qbar) (_ : IsOrbit μ l)
        (_ : WCert G l B d wt eqns χ World.alg),
      FIND b, LocalCerts G μ B d b) := by
  eff_intro' n G r a m l B d wt eqns χ μ hl hw
  let P := WCert G l B d wt eqns χ
  eff_have hp : describe P
  · eff
  eff_obtain b hb : large (fun p ι ↦
    (P World.complex ↔ P (World.residue p ι)) ∧
    (∀ i, Liftable (eqns i) p ι) ∧ (∀ i, Liftable (χ i) p ι))
  · eff_apply large_and
    · eff_apply Transfer.spread P
      eff_apply hp
    · eff [large_liftable]
  eff_use b
  · eff
  have hc := (Transfer.alg _ hp.can).mpr hw
  have good (p : Nat.Primes) (ι : Emb p) :
      LocalCert G μ p B d (fun j ↦ (l j).map ι) wt (eqs ι eqns) (eqs ι χ) := by
    constructor
    · intro j
      obtain ⟨σ,hσ⟩ := hl.exists_conj j
      exact ⟨ι.comp σ.toRingHom, by rw [← hσ, Cochar.map_map]⟩
    · exact (wCert_emb ι).mp ((Transfer.emb P ι hp.can).mp hc)
    · simp only [Cochar.base, Cochar.map_map, eqs_eqs]
      exact (wCert_emb _).mp ((Transfer.emb P _ hp.can).mp hc)
  let j (p : Nat.Primes) : Emb p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  constructor
  · exact fun p ↦ ⟨_,_,_,_,_,_,_,good p (j p)⟩
  · intro p h
    obtain ⟨hp',he,hχ⟩ := hb p h (j p)
    obtain ⟨E,e,e'⟩ := lift_family he
    obtain ⟨X,x,x'⟩ := lift_family hχ
    have one := good p (j p)
    have two := hp'.mp hc
    rw [← e, ← x] at one
    unfold P WCert at two
    rw [← e', ← x'] at two
    exact ⟨_,_,_,_,_,_,_,_,one,two⟩

end Search

open Search in
theorem CertSearch.assemblyStep [Logic] [Transfer] [EnumQbar]
    [CertExistence] [OrbitAlgorithm] [UnramAlgorithm] : CertSearch where
  can := by
    eff_intro' n G μ B hg hB
    eff_obtain r (hr) := OrbitAlgorithm.can n μ
    · eff
    · eff
    eff_obtain l hl := hr eff_snd
    eff_obtain s hs := find_shape n G r l B μ hg hl hB
    · eff
    · eff
    · eff
    · eff
    · eff
    let m := s.1
    let a := s.2.1
    let d := s.2.2.1
    let wt := s.2.2.2.2
    eff_obtain X hx : FIND X : (Fin a → Eqn n qbar) × (Fin m → Eqn n qbar),
      WCert G l B d wt X.1 X.2 World.alg
    · eff_search
      · obtain ⟨E,_,χ,_,h⟩ := hs
        refine ⟨(E,χ), (wCert_emb (RingHom.id qbar)).mpr ?_⟩
        simp only [World.gl_alg] at h
        unfold eqs
        simpa only [Cochar.map_id, MvPolynomial.map_id] using h
      · eff
      eff_intro X
      eff_apply can_semi_of_decide
      eff_apply Transfer.decide_alg
      eff [describe_wCert]
    eff_obtain b hb : FIND b, LocalCerts G μ B d b
    · eff_apply transfer n G r a m l B d wt X.1 X.2 μ hl hx
      all_goals eff
    eff_use (d,b)
    · eff
    · exact hb

end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
