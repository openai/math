module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Parameters
public import OAI.NumberTheory.Transcendence.MumfordTate.G.InputDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodEtale
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights
import OAI.NumberTheory.Transcendence.Groups.RSys.PolarRed
import OAI.NumberTheory.Transcendence.MumfordTate.G.CrPure

/-!
# Companions: simple conclusions

Finding pure pieces containing simple subrepresentations, transferring
Weil weights using trace compatibility, unramifiedness. Proves
`SimpleConclusions` under geometric hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Arith.Local Filter

variable {X : Sys K n} {φ : Phi} {w : ℤ}

/-- Independence of identification for rational characteristic polynomials. -/
lemma charpoly_realize {ℓ : Nat.Primes} (hx : X.Etale) {C : Matrix n n ℂ}
    (hc : IsRationalPoint ℚ C) {g : GK K} {f : Polynomial ℚ}
    (e : ((X.rho ℓ g).val * C).charpoly = f.map (algebraMap ℚ ℂ))
    (j : Idn ℓ) :
    (((tags X).realize j g).val * C).charpoly = f.map (algebraMap ℚ ℂ) := by
  obtain ⟨σ, hσ⟩ := (j.toStd_realize hx g).exists
  apply Polynomial.map_injective σ.toRingHom σ.injective
  rw [← Matrix.charpoly_map, Polynomial.map_map]
  change (twist σ (((tags X).realize j g).val * C)).charpoly = _
  have hσ' : twist σ ((tags X).realize j g).val = (X.rho ℓ g).val :=
    congrArg Units.val hσ
  rw [twist_matrix_mul, hc σ (.rat σ), hσ', e]
  congr 1
  exact Subsingleton.elim _ _

lemma weil_of_crPure (hx : X.Etale) (ht : X.TraceAgreement φ) (hw : X.CrPure φ w) :
    (tags X).Weil w := by
  filter_upwards [ht 1 X.isHom_id, hw] with p hp pw
  intro ι g hg ℓ hℓ j α ha
  obtain ⟨f, c, e⟩ := hp ι
  have cp := charpoly_realize hx isRationalPoint_one (e ℓ hℓ g hg) j
  rw [X.dR_one, mul_one] at c
  rw [mul_one] at cp
  have fn : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at c
    exact (charpoly_monic _).ne_zero c
  rw [cp, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at ha
  refine ⟨mem_algebraicClosure_iff.mpr ⟨f, fn, ha⟩, fun τ => pw ι _ ?_⟩
  rw [c, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  change Polynomial.aeval (galCEqv τ α) f = 0
  rw [Polynomial.aeval_algHom_apply, ha, map_zero]

lemma unram_tags {p ℓ : Nat.Primes} (hx : X.Etale) (hp : X.GoodEtaleAt p) (hne : ℓ ≠ p)
    (j : Idn ℓ) (ι : qbar →+* PadicAlgCl p) :
    Unram ((tags X).realize j) ι := by
  intro g hg σ h
  obtain ⟨τ, e⟩ := (j.toStd_realize hx σ).exists
  apply twist_injective τ
  rw [e, hp ℓ hne ι g hg σ h, twist_one]

variable {U : Fam (Tag K) n} {V : Fam (Tag K) m}

lemma Fam.Weil.of_mono (h : V.Weil w) {i} (he : U.Inter V i)
    (hi : Injective i.mulVec) : U.Weil w := by
  filter_upwards [h] with p hp
  intro ι g hg ℓ hℓ j α ha
  apply hp ι g hg ℓ hℓ j α
  rw [← Polynomial.dvd_iff_isRoot] at ha ⊢
  exact ha.trans (charpoly_dvd_of_injective (he _) hi)

lemma Fam.Weight.of_mono (h : V.Weight w) {i} (he : U.Inter V i)
    (hi : Injective i.mulVec) : U.Weight w := by
  intro z
  refine Units.ext (mat_cancel_left hi ?_)
  rw [he _, h z, gl_smul_val, gl_smul_val]
  simp

lemma Unram.of_mono {r : Fam (GK K) n} {s : Fam (GK K) m}
    {p : Nat.Primes} {ι : qbar →+* PadicAlgCl p} (h : Unram s ι)
    {i} (he : r.Inter s i) (hi : Injective i.mulVec) : Unram r ι := by
  intro g hg σ eq
  refine Units.ext (mat_cancel_left hi ?_)
  rw [he _, h g hg σ eq]
  simp

variable {geo gen : Pred K}

lemma Obj.unram (ctx : Context geo)
    (good : ∀ {n : FI} {X : Sys K n}, geo X → X.GoodEtale)
    (hu : Obj geo k U) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ℓ, ℓ ≠ p →
      ∀ j : Idn ℓ, ∀ ι : qbar →+* PadicAlgCl p, Unram (U.realize j) ι := by
  obtain ⟨_, _, hx, _, h, hi⟩ := hu.embedding ctx
  filter_upwards [good hx] with p hp
  exact fun _ hne j ι => (unram_tags (ctx.et hx) hp hne j ι).of_mono
    (fun _ => h.inter _) hi

lemma Fam.Simple.nonempty (hs : U.Simple k) : Nonempty n := by
  by_contra! h
  exact hs.lt.ne (Subsingleton.elim _ _)

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
private lemma nonempty_target [Nonempty n] {i : Matrix m n ℂ}
    (hi : Injective i.mulVec) : Nonempty m := by
  by_contra! h
  exact (one_ne_zero : (1 : n → ℂ) ≠ 0) (hi (Subsingleton.elim _ _))

/-- Finding a pure piece containing the simple object: embed it in a
rational object, then use the filtration. -/
lemma Obj.pure_piece (ctx : Context geo)
    (weights : ∀ {m : FI} {Y : Sys K m}, geo Y → Y.Weights RI.hod)
    (hu : Obj geo k U) (hs : U.Simple k) :
    ∃ (w : ℤ) (m : FI) (Y : Sys K m), geo Y ∧ Y.PureWeight RI.hod w ∧
      ∃ i, U.IsHom k (tags Y) i ∧ Injective i.mulVec := by
  obtain ⟨_, X, hx, i, hi, hi'⟩ := hu.embedding ctx
  generalize hQ : (∃ _, _) = Q
  let P : Pred K := fun _ _ _ Z =>
    ∀ a, U.IsHom k (tags Z) a → Injective a.mulVec → Q
  refine (weights hx).induction P ?_ ?_ i hi hi'
  · intro w m Y h hw a ha hinj
    rw [← hQ]
    exact ⟨w, m, Y, ctx.closed.subquotient hx h, hw, a, ha, hinj⟩
  intro _ _ _ _ A B C f g hf hg hinj hsurj he _ _ h ih ih' a ha hai
  have hb := ctx.closed.subquotient hx h
  have hfh := ((ctx.morphism (ctx.closed.subquotient hb (.of_mono hf hinj)) hb f).mpr hf).mono
    (bot_le (a := k))
  have hgh := ((ctx.morphism hb (ctx.closed.subquotient hb (.of_epi hg hsurj)) g).mpr hg).mono
    (bot_le (a := k))
  by_cases hz : g * a = 0
  · have le : a.mulVecLin.range ≤ f.mulVecLin.range := by
      rintro _ ⟨v, rfl⟩
      exact (he (a *ᵥ v)).mp (by rw [mulVec_mulVec, hz, zero_mulVec])
    obtain ⟨z, rfl⟩ := mat_range_lift le
    refine ih z (hfh.cancel_left hinj ha) (fun x y h => hai ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, h]
  · exact ih' _ (hgh.comp ha) (hs.minj (hgh.comp ha) hz)

variable [NumberField K]

/-- Pure witness property, from the geometric realization theory:
every pure stage is a subquotient of a projective stage (of the
specified kind) coming from the rational base. -/
def Witnesses (spaces : GeoPred) (proj : ℤ → Pred K) : Prop :=
  ∀ {w : ℤ} {n : FI} [Nonempty n] {X : Sys K n}, spaces K X → X.PureWeight RI.hod w →
    ∃ (m : FI) (Y : Sys ⊥ m), spaces ⊥ Y ∧ Y.PureWeight RI.hod w ∧
      proj w (Y.base bot_le) ∧ X.Subquotient (Y.base bot_le)

/-- Bundle of comparison inputs including Frobenius. -/
structure FrobSetting (spaces : GeoPred) (t : Sys ⊥ Unit) (gen : Pred K) (φ : Phi) : Prop
    extends Setting spaces t gen where
  geometry : G.Geometry spaces t φ
  trace : TraceAgreementAll spaces φ
  unramified : AllSys spaces (fun _ _ _ _ _ X => X.GoodEtale)

variable {spaces : GeoPred} {t : Sys ⊥ Unit} {proj : ℤ → Pred K}
variable (s : FrobSetting spaces t gen φ)
include s

lemma FrobSetting.unram (hu : Obj (spaces K) k U) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ℓ, ℓ ≠ p →
      ∀ j : Idn ℓ, ∀ ι : qbar →+* PadicAlgCl p, Unram (U.realize j) ι :=
  hu.unram s.base.toContext (fun hx => s.unramified _ hx)

theorem FrobSetting.simple [StructureTheory] [Chevalley] (wit : Witnesses spaces proj)
    (weights : ∀ {m : FI} {Y : Sys K m}, spaces K Y → Y.Weights RI.hod) :
    SimpleConclusions (spaces K) gen proj where
  unram hu := s.unram hu
  exists_series U := U.exists_series _
  correspondence := s.base.simpleCorrespondence
  pure hu hs := by
    have c := s.base.toContext
    obtain ⟨w, l, X, hx, hw, i, hi, hinj⟩ := hu.pure_piece c weights hs
    have := hs.nonempty
    have := nonempty_target hinj
    obtain ⟨m, Y, hy, py, hproj, hsub⟩ := wit hx hw
    let Z : Sys K m := Y.base bot_le
    have hz : spaces K Z := s.basic.base hy _
    have pol := s.basic.polarizable Z hz w py
    obtain ⟨j, hj, hj'⟩ := pol.subquotient_iff_mono.mp hsub
    have hjt := (c.morphism hx hz _).mpr hj
    have a := (hjt.mono bot_le).comp hi
    have ai := minj_mul hj' hinj
    have wei : (tags Z).Weil w :=
      weil_of_crPure (c.et hz) (s.trace _ hz)
        ((s.geometry.crPure _ hy w py).base (s.geometry.crFixed _ hy) _)
    refine ⟨w, Fam.Weight.of_mono (V := tags X) hw hi.inter hinj, wei.of_mono a.inter ai,
      m, Z, hz, hproj, ?_⟩
    have rd := (c.redCtx.obj (X := Z) ⟨hz, pol.reductive⟩ qbar).reductive c
    have hz' := c.obj hz qbar
    have ss := (hz'.semisimple_qbar c).mpr (Fam.semisimple_top rd)
    obtain ⟨p, hp, e⟩ := hz'.split_mono c ss a ai
    exact ⟨_, p, a, hp, e⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
