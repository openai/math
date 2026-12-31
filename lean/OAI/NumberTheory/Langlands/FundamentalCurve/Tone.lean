module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Intrinsic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
public import OAI.NumberTheory.Langlands.FundamentalCurve.CalibrationRestore
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Calibers
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceCalibrated
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.CaliperScale
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalDense

/-!
# Intrinsic scaled identification of harmonic representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift Product

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k]
  {G H : Ground} {D E : Display k}


omit [Points k] in
abbrev ink (M : Marks G.Pt D) (o : G.Retained) : Markings D :=
  fun i => M.patch (o.slot i)

omit [Points k] in
abbrev notes (M : Marks G.Pt D) (o : G.Retained) :=
  M.orders.setup (ink M o).approvals


variable {S : Deck D G.Z} {T : Deck E H.Z}
  {M : Marks G.Pt D} {N : Marks H.Pt E}
  {o : G.Retained} {p : H.Retained}
  {V : Harmonic G.K} {W : Harmonic H.K}
  {l : (notes M o).Leaf V} {m : (notes N p).Leaf W}
  {d : Div G →ₗ[ℝ] ℝ} {e : Div H →ₗ[ℝ] ℝ}
  {C : Display k} {F : DisplayMap C D} {F' : DisplayMap C E}

/-- Compatibility of a motion on the sites with one span leg, up to arrows
(no coherence needed). -/
def Squares (F : DisplayMap C D) (u : DisplayMap C C) (v : DisplayMap D D) : Prop :=
  ∀ X, ∃ a : v.obj (F.obj X) ⟶ F.obj (u.obj X), baseMap a = 𝟙 _

def Equivariant (w : UnaryWitness S.move T.move)
    (F : DisplayMap C D) (F' : DisplayMap C E) : Prop :=
  ∀ z, ∃ u, Squares F u (S.move z) ∧ Squares F' u (T.move (w.motion z))

omit [Points k] in
private theorem through {U : Deco.Family D} {u : DisplayMap C C} {v : DisplayMap D D}
    (sq : Squares F u v) (h : U.Mapping U v) :
    (U.restrict F).Mapping (U.restrict F) u := by
  intro X
  obtain ⟨a,eq⟩ := sq X
  have t := (U.hom a).comp (h (F.obj X))
  rw [eq] at t
  simpa using! t

private theorem through_gpull {U : Deco.Family D} {P : Deco.Family C}
    {u : DisplayMap C C} {v : DisplayMap D D} (sq : Squares F u v)
    (h : U.Mapping U v) (a : U.Mapping P F) (b : P.Mapping P u)
    (x : Γₘ U.O) :
    a.gpull (h.gpull x) = b.gpull (a.gpull x) := by
  choose s hs using sq
  rw [Deco.Family.Mapping.gpull_comp, Deco.Family.Mapping.gpull_comp]
  exact Deco.Family.Mapping.gpull_arrow _ _ s hs x

variable [G.Places] [H.Places] [G.OrbitRules] [H.OrbitRules]
variable {w : UnaryWitness S.move T.move}

variable (l m d e F F') in
/-- Recovery: representation isomorphism, actual correspondence of forms by
restriction to the common dense span, and common scaling of pairing and degrees. -/
structure Tone (r : Readback w M N) where
  caliper : (notes M o).Caliper (notes N p) F F' r.profiles.toLinearMap
  cle : V ≃L[ℂ] W
  match_forms (x) : ((notes M o).family.mapping_restrict F).gpull (l.forms x) =
    caliper.mapping.gpull (m.forms (cle x))
  intertwine (z x) : cle (V.ρ z x) = W.ρ (w.motion z) (cle x)
  factor : ℝ
  pos : 0 < factor
  degree (q) : e (r.profiles q) = factor * d q
  pairing (x y) : inner ℂ (cle x) (cle y) = factor * inner ℂ x y

variable [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
variable [IsSite D] [IsSite E] [IsSite C] [IsDense F] [IsDense F']

theorem tone [Setup.HaveCalipers k] [HaveOmega k]
    (mf : M.Fracs) (nf : N.Fracs)
    (s : Solo G S l d) (t : Solo H T m e) (r : Readback w M N)
    (span : ∀ I, I.restrict F = (w.eqn I).restrict F')
    (equivariance : Equivariant w F F') :
    Nonempty (Tone l m d e F F' r) := by
  obtain ⟨perm, hperm⟩ := r.retained span o p
  have h : (notes M o).Caliper (notes N p) F F' r.profiles.toLinearMap :=
    Setup.HaveCalipers.get perm s.good t.good (r.comparable span mf nf)
      (r.comparable_symm span mf nf) hperm
  let P := (notes M o).family.restrict F
  have a : (notes M o).family.Mapping P F := (notes M o).family.mapping_restrict F
  have b : (notes N p).family.Mapping P F' := h.mapping
  have := s.good
  have := t.good
  have ha := a.gpull_bijective (fun _ => rfl)
  have hb := b.gpull_bijective (fun X => congrArg (fun U => U.dec X) h.eq.symm)
  let A : V ≃ₗ[ℂ] Γₘ P.O := LinearEquiv.ofBijective (a.gpull.comp l.forms)
    (ha.comp s.unary.bijective)
  let B : W ≃ₗ[ℂ] Γₘ P.O := LinearEquiv.ofBijective (b.gpull.comp m.forms)
    (hb.comp t.unary.bijective)
  let L := A.trans B.symm

  have match_forms (x) : a.gpull (l.forms x) = b.gpull (m.forms (L x)) :=
    (B.apply_symm_apply (A x)).symm
  have intertwine_pull (z x) : L (V.pull z x) = W.pull (w.motion z) (L x) := by
    obtain ⟨u, su, tu⟩ := equivariance z
    have c : P.Mapping P u := through su (s.compare z).mapping
    apply B.injective
    change b.gpull (m.forms _) = b.gpull (m.forms _)
    have hx : ((s.compare z).mapping).gpull (l.forms x) = l.forms (V.pull z x) :=
      (s.moves z).forms x
    have hy : ((t.compare (w.motion z)).mapping).gpull (m.forms (L x)) =
        m.forms (W.pull (w.motion z) (L x)) := (t.moves _).forms _
    rw [← match_forms, ← hx, ← hy, through_gpull su _ a c, through_gpull tu _ b c, match_forms]
  have intertwine (z x) : L (V.ρ z x) = W.ρ (w.motion z) (L x) := by
    have hy := intertwine_pull z⁻¹ x
    simp only [Harmonic.pull, smul_apply, map_smul] at hy
    rw [show (w.motion z⁻¹).1.toAdd = (z⁻¹).1.toAdd from Real.exp_injective
      (r.scale_eq _), map_inv w.motion, inv_inv, inv_inv] at hy
    exact smul_right_injective _ (by exact_mod_cast Real.exp_ne_zero _) hy

  have : Nontrivial V := by
    obtain ⟨P, _, hp, _⟩ := s.voice
    exact Function.Injective.nontrivial (Subtype.val_injective (p := fun x => x ∈ P))

  have sd (y) : ∃ q, d q = y := by
    obtain ⟨p,hp,_⟩ := s.unit
    exact ⟨y • p, by simp [hp]⟩
  obtain ⟨_, sr⟩ := s.ready
  obtain ⟨_, tr⟩ := t.ready
  obtain ⟨c, cpos, dc, nc, ip⟩ :=
    h.scale (s.trace.calibrated sr) (t.trace.calibrated tr) sd L match_forms
  have bound x : ‖L x‖ ≤ Real.sqrt c * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt cpos.le,nc]
  have back y : ‖L.symm y‖ ≤ (Real.sqrt c)⁻¹ * ‖y‖ := by
    rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.2 cpos), ← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_pos.2 cpos).ne', one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt cpos.le,← nc,L.apply_symm_apply]
  let cle : V ≃L[ℂ] W :=
    { L with
      continuous_toFun := (L.toLinearMap.mkContinuous _ bound).continuous
      continuous_invFun := (L.symm.toLinearMap.mkContinuous _ back).continuous }
  exact ⟨⟨h, cle, match_forms, intertwine, c, cpos, dc, ip⟩⟩


variable {f : DisplayMap C S.quot} [IsDense f] {g : DisplayMap C T.quot} [IsDense g]
  (a : Deck.Alignment f.view g.view)

theorem aligned_tone [Setup.HaveCalipers k] [HaveOmega k]
    (mf : Candidate S M) (nf : Candidate T N)
    (s : Solo G S l d) (t : Solo H T m e) (r : Readback (witness a) M N) :
    Nonempty (Tone l m d e (left a) (right a) r) :=
  tone mf.marks.toFracs nf.marks.toFracs s t r (span a) fun z =>
    ⟨(a.turnLabel z).siteMap,
      fun _ => ⟨_, (a.turn_source z).base_bridge _⟩,
      fun _ => ⟨_, (a.turn_target z).base_bridge _⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Readback

open Sites

variable {k : Type} [CommRing k] {D E : Display k}
  {G H : Ground} [G.Places] [H.Places] [G.OrbitRules]
  [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
  {M : Marks G.Pt D} {N : Marks H.Pt E}
  {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E} {w : UnaryWitness T S}

/-- Profile-action compatibility for the SES comparison. -/
theorem profiles_turn (r : Readback w M N) (z p) :
    r.profiles (G.turn z p) = H.turn (w.motion z) (r.profiles p) := by
  ext y
  obtain ⟨x, rfl⟩ := r.pt.surjective y
  rw [H.turn_apply, r.profiles_apply, G.turn_apply, ← r.equivariant, r.profiles_apply,
    r.scale_eq, ← (Ground.OrbitRules.place_eq x (z • x)).mpr ⟨z, rfl⟩, mul_left_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.Readback
