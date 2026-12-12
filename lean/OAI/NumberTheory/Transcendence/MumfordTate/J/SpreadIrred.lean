module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadFiniteEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverIncidence
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# Geometric irreducibility

Find a surjective torus word in cocharacters. ACF transfer preserves
its surjectivity. This gives an integral domain: over the algebraic closure
the coordinate ring (reduced by smoothness) injects into the torus ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Model

open Matrix Groups

local notation "GLm" => GeneralLinearGroup.map

variable {K : Type} [Field K]

open MvPolynomial in
private lemma generic_torus (K : Type) [Field K] (ι : Type) [Fintype ι] :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra K P) (_ : Algebra.FiniteType K P)
      (_ : IsDomain P) (u : ι → Pˣ), ∀ x : ι → Kˣ, ∃ f : P →ₐ[K] K, ∀ i, f (u i) = (x i).val := by
  let d : MvPolynomial ι K := ∏ i, X i
  let P := Localization.Away d
  have := IsLocalization.Away.finitePresentation (S := P) d
  have hu (i : ι) : IsUnit (algebraMap (MvPolynomial ι K) P (X i)) :=
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem X (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit d)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _
  refine ⟨P, inferInstance, inferInstance,
    .trans (S := MvPolynomial ι K) inferInstance inferInstance,
    IsLocalization.Away.isDomain P hd, fun i => (hu i).unit, fun x => ?_⟩
  have h : IsUnit (aeval (fun i => (x i).val) d) := isUnit_iff_ne_zero.mpr (by
    simpa [d] using Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ Finset.univ) => (x i).ne_zero)
  exact ⟨IsLocalization.Away.liftAlgHom d h, fun i => by
    rw [IsLocalization.Away.liftAlgHom_apply, IsUnit.unit_spec, IsLocalization.Away.lift_eq]
    exact aeval_X _ _⟩

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n}

private def torusWord {N : ℕ} (a : Fin N → Cochar n K) (x : Fin N → Kˣ) :=
  seqProd fun i => (a i).hom (x i)

private lemma isDomain_torusWord [IsAlgClosed K] [Algebra.Smooth K (G.Coord K)]
    (hs : G.ClosureIdeal K) {N : ℕ} (a : Fin N → Cochar n K)
    (h : Set.range (torusWord a) = G.pts K) :
    IsDomain (G.Coord K) := by
  obtain ⟨P,_,_,_,_,u,hu⟩ := generic_torus K (Fin N)
  let y := seqProd fun i => ((a i).base P).hom (u i)
  have e (f : P →ₐ[K] K) : GLm f.toRingHom y =
      torusWord a (fun i => Units.map f.toMonoidHom (u i)) := by
    unfold y torusWord Cochar.base
    have ef : f.toRingHom.comp (algebraMap K P) = RingHom.id _ :=
      RingHom.ext fun x => (f.commutes x).trans (by simp)
    simp_rw [map_seqProd, Cochar.map_hom, Cochar.map_map, ef, Cochar.map_id]
  have sep : JointTest fun f : P →ₐ[K] K => f.toRingHom := fun x z w =>
    sub_eq_zero.mp (eq_zero_of_forall_algHom K K fun f => by
      rw [map_sub]; exact sub_eq_zero.mpr (w f))
  have hy := sep.mem (G := G) (x := y) |>.mpr fun f => by
    rw [e f, ← h]
    exact Set.mem_range_self _
  have := isReduced_of_smooth K (G.Coord K)
  refine Function.Injective.isDomain (evalPoint K hy) (fun x z he =>
    sub_eq_zero.mp (eq_zero_of_forall_algHom K K fun g => ?_))
  obtain ⟨v,hv⟩ := h.ge (G.map_mem g.toRingHom hs.universal_mem)
  obtain ⟨f,hf⟩ := hu v
  have eg : f.comp (evalPoint K hy) = g := hs.hom_ext (by
    change GLm f.toRingHom (GLm (evalPoint K hy).toRingHom _) = _
    rw [hs.eval_universal, e, show (fun i => Units.map f.toMonoidHom (u i)) = v from
      funext fun i => Units.ext (hf i), hv])
  rw [map_sub, ← eg]
  exact sub_eq_zero.mpr (congrArg f he)

open ACF ACF.Spread Effective

private abbrev Letters (n : Type) := Σ N : ℕ, Fin N → n → ℤ

private def WordCert (G : Model n) (l : Letters n) (w : World) :=
  ∃ g : Fin l.1 → GL n w.K, Set.range (torusWord fun i => (l.2 i, g i)) = G.pts w.K

variable [Logic] [EnumQbar]

omit [EnumQbar] in
private theorem can_word :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (l : Letters n),
      describe (WordCert G l)) := by
  unfold WordCert torusWord seqProd
  acf_eff

private theorem can_word_spread :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n), ALL (μ : Cochar n qbar) (_ : Generating G μ),
      FIND b : ℕ,
        (∃ l, WordCert G l (World.emb (RingHom.id qbar))) ∧
        ∀ p : Nat.Primes, b < p.val → ∃ l ι, WordCert G l (World.residue p ι)) := by
  eff_intro' n G μ h
  eff_obtain l hl : FIND l, WordCert G l World.complex
  · eff_search
    · obtain ⟨N,v,hv,-⟩ := h.exists_algWord []
      let a := fun i => ((v i).cochar μ).base ℂ
      exact ⟨⟨N, fun i => (a i).1⟩, fun i => (a i).2, hv⟩
    · eff
    eff_intro l
    eff_apply can_semi_of_decide
    eff_apply (Closed.decide (algebraMap qbar ℂ))
    eff_apply can_word n G l World.complex
    all_goals eff
  eff_have hd := can_word n G l
  any_goals try eff
  eff_obtain b hb := Closed.spread (WordCert G l)
  · eff_apply hd
  eff_use b
  · eff
  refine ⟨⟨l, (Closed.emb _ _ hd.can).mp hl⟩, fun p hp => ?_⟩
  let ι : qbar →+* Arith.Local.Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  exact ⟨l, ι, (hb p hp ι).mp hl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.Model

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

lemma Inverted.weaken' {R : Type} [CommRing R] {a b : ℕ} (h : Inverted b R) (hle : a ≤ b) :
    Inverted a R := fun _ hn hna => h _ hn (hna.trans hle)

open Arith.Local in
lemma Inverted.kbar {p : Nat.Primes} {b : ℕ} (hp : b < p.val) : Inverted b (kbar p) :=
  (Inverted.zmod hp).map (ZMod.castHom (dvd_refl p.val) _)

namespace Model

open Effective ACF ACF.Spread

theorem can_spread [Logic] [EnumQbar] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n), ALL (μ : Cochar n qbar)
        (_ : Generating G μ) (_ : G.Reduced),
      FIND b : ℕ, ∀ a ≥ b, G.Spread a ∧
        ∀ p : Nat.Primes, a < p.val → IsDomain (G.Coord (kbar p))) := by
  eff_intro' n G μ h hr
  eff_obtain c hc := can_smoothAways n G h.isGroup hr
  any_goals try eff
  eff_obtain d hd := can_word_spread n G μ h
  any_goals try eff
  eff_use max c d
  · eff
  intro b hb
  rw [ge_iff_le,max_le_iff] at hb
  have dom (w : World) (hw : Inverted c w.K) {l} (hl : WordCert G l w) :
      IsDomain (G.Coord w.K) := by
    have := (hc hw).2
    obtain ⟨_,ha⟩ := hl
    exact isDomain_torusWord (hc hw).1 _ ha
  have sp (p : Nat.Primes) (hp : b < p.val) : IsDomain (G.Coord (kbar p)) := by
    obtain ⟨l,ι,hl⟩ := hd.2 p (hb.2.trans_lt hp)
    exact dom (World.residue p ι) (Inverted.kbar (hb.1.trans_lt hp)) hl
  refine ⟨⟨fun hR => (hc (hR.weaken' hb.1)).1, fun hR => (hc (hR.weaken' hb.1)).2, ?_,
    fun p hp => ?_, fun hR => (hc (hR.weaken' hb.1)).1.group h.isGroup⟩, sp⟩
  · obtain ⟨l,hl⟩ := hd.1
    have hi : Inverted c qbar := fun n hn _ => isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
    have : IsDomain (G.Coord qbar) := dom (World.emb (RingHom.id qbar)) hi hl
    infer_instance
  · have := sp p hp
    infer_instance

end Model
end OAI.NumberTheory.Transcendence.MumfordTate.J
