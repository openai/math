module

public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import OAI.NumberTheory.Transcendence.ACF.Transfer
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualIncidence
public import OAI.NumberTheory.Transcendence.MumfordTate.J.LWSpec
public import OAI.NumberTheory.Transcendence.ACF.Core
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.MumfordTate.J.Symbolic
import OAI.NumberTheory.Transcendence.Eff.Nested


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Residual
open Matrix Arith.Local

variable {n : Type} [Fintype n] [DecidableEq n] {G : Model n} {c : Cover G}
variable {K : IntermediateField ℚ ℂ} {ρ : GK K →* GL n ZHat} {p : Nat.Primes}
variable {μ' : Cochar (Fin c.m) qbar}

lemma tameRow_fr {m : ℕ} (ν : Cochar (Fin m) (kbar p)) (b : ℕ) (x : (kbar p)ˣ) :
    tameRow p.val (fun i : Fin b => ν.fr p.val i.val) x = ν.frProd p.val b x := by
  unfold tameRow row seqProd Cochar.frProd
  congr 1
  apply List.ext_getElem <;> simp

omit [DecidableEq n] in
theorem tameLevel_ne : NeZero (tameLevel n) := ⟨(Nat.factorial_pos _).ne'⟩
attribute [local instance] tameLevel_ne

theorem row_exists (ht : Tame c μ' ρ p) (ι : qbar →+* Qpbar p) :
    ∃ r : Fin (tameLevel n) → Cochar (Fin c.m) (kbar p),
    Allowed p.val c r (S ρ p) ∧ IsConjugate c.H (μ'.red p ι) (r 0) ∧
      ∀ j, (r j).1 = (μ'.red p ι).1 := by
  obtain ⟨y,hy,h⟩ := ht.tuple ι
  refine ⟨fun i => ((μ'.red p ι).conj y).fr p.val i.val, {
    mem i x := h.mem _ _
    commute i j s t := h.commute ..
    fixed t ht := by rw [tameRow_fr]; exact h.prod_fixed _ ht
    target_mem t ht := by rw [tameRow_fr]; exact localRedInertia_le ρ p ι (h.prod_inertia _ ht)
  }, ⟨y,hy,?_⟩, fun j => rfl⟩
  intro t
  simp only [Fin.val_zero, Cochar.fr_zero, Cochar.conj_hom]

theorem red_rep (hc : c.ModGood p) (hρ : IsRep G ρ) (g : GK K) :
    redRep ρ p g ∈ rp p.val G :=
  (mem_rp _ hc.iso.target).mpr ⟨hρ.redRep_mem p g, Cover.ModGood.red_fr (localRep ρ p g)⟩

theorem primary (hc : c.ModGood p) (hρ : IsRep G ρ)
    {x m} (hx : x ∈ (redRep ρ p).range) (hm : x ^ p.val ^ (m : ℕ) = 1) :
    x ∈ (projHom p.val hc.iso.toIsHom).range := by
  rcases hx with ⟨g,rfl⟩
  exact primary_mem_projHom_range _ hc.iso hc.card (red_rep hc hρ g) hm

theorem S_le (hc : c.ModGood p) (hρ : IsRep G ρ) (ht : Tame c μ' ρ p) :
    S ρ p ≤ (projHom p.val hc.iso.toIsHom).range := by
  rw [← iSup_localRedInertia]
  refine iSup_le fun ι x hx => ?_
  obtain ⟨y,-,h⟩ := ht.tuple ι
  obtain ⟨s,hs,t,ht,rfl,k,hk⟩ := h.generate x hx
  refine Subgroup.mul_mem _ ?_ (primary hc hρ (S_le_range ρ p (localRedInertia_le ρ p ι ht)) hk)
  exact (mem_projHom_range _ _).mpr ⟨_, h.prod_mem _, h.prod_fixed _ hs, rfl⟩

theorem result (hp : 3 ≤ p.val) (hρ : IsRep G ρ)
    (hc : c.ModGood p) (ht : Tame c μ' ρ p) (hd : RB G ρ p 2)
    {a : ℕ} {l : Fin a → Cochar (Fin c.m) qbar} (hl : IsOrbit μ' l)
    {ι : qbar →+* Qpbar p}
    (he : Estimates p.val c (tameLevel n) (fun i => (l i).red p ι)) :
    ResidualPlus c ρ p := by
  have hgen : (projHom p.val hc.iso.toIsHom).range ≤ core p.val (S ρ p) := by
    refine generate hp hc.iso he _ (red_rep hc hρ) hd (fun g _ => conj_mem_S ρ p g) ?_
    intro i
    obtain ⟨σ,hσ⟩ := hl.exists_conj i
    have eq : (l i).red p ι = μ'.red p (ι.comp σ.toRingHom) := by
      rw [← hσ, Cochar.red, Cochar.map_map]
      rfl
    rw [eq]
    exact row_exists ht _
  have eq := le_antisymm (S_le hc hρ ht) (hgen.trans (core_le _))
  refine {
    star x := ?_
    coprime := (S_le hc hρ ht).trans hgen
    primary x m hx hm := eq.symm ▸ primary hc hρ hx hm
  }
  rw [eq]
  constructor
  · intro hx
    have hh := hc.zp.star_subset hx
    exact ⟨hh,(hc.star_iff_projHom hh).mp hx⟩
  · rintro ⟨hh,hx⟩
    exact (hc.star_iff_projHom hh).mpr hx

/-! ### First-order certificates -/

open ACF Groups
variable {a b : ℕ} {R : Type} [Field R]

/-- Simultaneous certificates for the group and double-locus estimates
at some bounded word length. -/
def TestAt (f : Family c a b R) (T : GL (Fin b) R) (L N d e : ℕ) : Prop :=
  e + d = 2 * Fintype.card (Var n a b N) ∧
  LW.Cert d L (glEntries '' c.H.pts R) ∧
  ∃ P : MvPolynomial (Var n a b N) R, P.totalDegree ≤ L ∧ P ≠ 0 ∧
    LW.Cert e L (double (principal P) (script f T N))

def Test (f : Family c a b R) (T : GL (Fin b) R) (L : ℕ) : Prop :=
  ∃ N ≤ L, ∃ d ≤ L, ∃ e ≤ L, TestAt f T L N d e

omit [DecidableEq n] in
theorem Test.mono {f : Family c a b R} {T} {L L'}
    (h : Test f T L) (le : L ≤ L') : Test f T L' := by
  obtain ⟨N,hN,d,hd,e,he,hde,hg,P,hP,hne,hs⟩ := h
  exact ⟨N,hN.trans le,d,hd.trans le,e,he.trans le,hde,hg.mono le,
    P,hP.trans le,hne,hs.mono le⟩

omit [DecidableEq n] in
theorem Family.HasIncidence.exists_test [LW.Toolkit] {f : Family c a b ℂ}
    (h : f.HasIncidence) (T) : ∃ L, Test f T L := by
  obtain ⟨N,d,e,P,hde,⟨x,hx⟩,hs,hg⟩ := h T
  obtain ⟨u,hu⟩ := LW.Toolkit.char_zero hs.1 hs.2
  obtain ⟨v,hv⟩ := LW.Toolkit.char_zero hg.1 hg.2
  refine ⟨N+d+e+P.totalDegree+u+v,N,by omega,d,by omega,e,by omega,
    hde,hv.mono (by omega),P,by omega,?_,hu.mono (by omega)⟩
  rintro rfl
  exact hx (map_zero _)

/-! ### Parameter tuple -/

abbrev Param (c : Cover G) (a b : ℕ) (R : Type) [Field R] :=
  (Fin a → Fin b → GL (Fin c.m) R) ×
  (Samples n → GL (Fin c.m) R) × GL (Fin b) R

def paramFamily (l : Fin a → Cochar (Fin c.m) R) (x : Param c a b R) :
    Family c a b R :=
  ⟨fun i j => ((l i).1, x.1 i j), x.2.1⟩

variable [NeZero b]

def Pass (l : Fin a → Cochar (Fin c.m) R) (L : ℕ) (x : Param c a b R) : Prop :=
  (paramFamily l x).Valid l → Test (paramFamily l x) x.2.2 L

theorem estimates [LW.Toolkit] [CharP R p.val]
    {l : Fin a → Cochar (Fin c.m) R} {L : ℕ}
    (h : ∀ x : Param c a b R, Pass l L x) (hp : 10 * L < p.val) :
    Estimates p.val c b l := by
  intro f hw hv T
  let x : Param c a b R := (fun i j => (f.rows i j).2, f.samples,T)
  have heq : paramFamily l x = f :=
    congrArg (Family.mk · f.samples) (funext₂ fun i j => Prod.ext (hw i j).symm rfl)
  specialize h x
  unfold Pass at h
  rw [heq] at h
  have hL : L < p.val := by omega
  obtain ⟨N,-,d,-,e,-,hde,hg,P,hP,hne,hs⟩ := h hv
  exact ⟨N,d,e,P,hde,hne,by omega,LW.Toolkit.bound hs hL,LW.Toolkit.bound hg hL⟩

/-! ### Label tuple at a world -/

def atWorld (w : World) (μ : Cochar n qbar) : Cochar n w.K :=
  (μ.1, w.gl μ.2)

theorem atWorld_complex (μ : Cochar n qbar) : atWorld World.complex μ = μ.base ℂ :=
  Prod.ext rfl (World.gl_complex μ.2)

/-- The formula we'll transfer: every valid parameter passes
at level L. -/
def Uniform (c : Cover G) (b : ℕ) [NeZero b]
    (l : Fin a → Cochar (Fin c.m) qbar) (L : ℕ) (w : World) : Prop :=
  ∀ x : Param c a b w.K, Pass (fun i => atWorld w (l i)) L x

variable {l : Fin a → Cochar (Fin c.m) qbar}

/-- Every valid parameter over ℂ passes at some level. This will give
`Uniform` at some level, via compactness. -/
theorem pass_complex [LW.Toolkit] [TangentTheory] [MaximalCoverTheory]
    {μ : Cochar n qbar} (hg : Generating G μ) (hc : c.IsMaximal μ)
    (hu : c.IsLift μ μ') (hl : IsOrbit μ' l)
    (x : Param c a b ℂ) :
    ∃ L, Pass (fun i => atWorld World.complex (l i)) L x := by
  rw [funext (fun i => atWorld_complex (l i))]
  unfold Pass
  by_cases hv : (paramFamily (fun i => (l i).base ℂ) x).Valid (fun i => (l i).base ℂ)
  · obtain ⟨L,hL⟩ := (hv.incidence hl hu hc hg).exists_test x.2.2
    exact ⟨L,fun _ => hL⟩
  · exact ⟨0,fun hv' => (hv hv').elim⟩

theorem residual_of_uniform [LW.Toolkit] (hp : 3 ≤ p.val) (hρ : IsRep G ρ)
    (hc : c.ModGood p) (ht : Tame c μ' ρ p) (hd : RB G ρ p 2)
    (hl : IsOrbit μ' l) {L} (hL : 10 * L < p.val) {ι : qbar →+* Qpbar p}
    (h : Uniform c (tameLevel n) l L (World.residue p ι)) :
    ResidualPlus c ρ p := by
  have he (i) : atWorld (World.residue p ι) (l i) = (l i).red p ι := by
    refine Prod.ext rfl (World.gl_residue ?_)
    obtain ⟨σ,he⟩ := hl.exists_conj i
    change IsInt ((l i).map ι).2
    rw [← he, Cochar.map_map]
    exact ht.int _
  unfold Uniform at h
  rw [funext he] at h
  exact result hp hρ hc ht hd hl (estimates h hL)

end OAI.NumberTheory.Transcendence.MumfordTate.J.Residual
end

/-! ### Symbolic descriptions -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Residual
open Matrix Arith.Local ACF Groups Effective

local macro "INDEX " n:ident ", " body:term : term =>
  `(ALL ($n:ident : Type) [Fintype $n] [DecidableEq $n] [ERep $n],
    finData $n ⟶ₑ $body)
local macro "COVER " w:ident n:ident G:ident c:ident ", " body:term : term =>
  `(ALL $w:ident : World, INDEX $n, INPUT ($G:ident : Model $n) ($c:ident : Cover $G), $body)
local macro "FAM " w:ident n:ident G:ident c:ident a:ident b:ident ", " body:term : term =>
  `(COVER $w $n $G $c, INPUT ($a:ident $b:ident : ℕ), $body)

@[local effect] lemma get_count : Can (INDEX n, getE (count n)) := by
  unfold count
  eff

local instance {w : World} {n : Type} [Fintype n] {G : Model n} {c : Cover G} {a b : ℕ} :
    SRep w (Family c a b w.K) :=
  SRep.via (fun f => (f.rows,f.samples))

@[local effect] lemma sd_family :
    Can (FAM w n G c a b,
      mapper w (fun f : Family c a b w.K => f.rows) ∧ₑ
      mapper w (fun f : Family c a b w.K => f.samples)) := by
  eff_intro' w n G c a b
  eff_split
  all_goals
    eff_intro Γ f _ h
    eff_change sd Γ f.rows ∧ₑ sd Γ f.samples at h
  · eff_apply h eff_fst
  · eff_apply h eff_snd

variable [Logic]

@[local effect] lemma sd_atWorld :
    Can (INDEX n, ALL w : World, INPUT μ : Cochar n qbar, constSym w (atWorld w μ)) := by
  unfold atWorld
  acf_eff

@[local effect] lemma sd_samples :
    Can (COVER w n G c, mapper w (SamplesAd c (K := w.K))) := by
  unfold SamplesAd ad
  acf_eff

@[local effect] lemma sd_conjugate :
    Can (INDEX n, ALL w : World, INPUT G : Model n, mapper₂ w (IsConjugate G (K := w.K))) := by
  unfold IsConjugate
  acf_eff

@[local effect] lemma sd_valid :
    Can (FAM w n G c a b,
      ALL [NeZero b], mapper₂ w (fun (f : Family c a b w.K) l => f.Valid l)) := by
  eff_intro' w n G c a b Γ f l
  acf_via SamplesAd c f.samples ∧
    (∀ i j x, (f.rows i j).hom x ∈ c.H.pts w.K) ∧
    ∀ i, IsConjugate c.H (l i) (f.rows i 0)
  · acf_eff
  · exact propext ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩, fun h => ⟨h.samples,h.mem,h.matches_row⟩⟩

omit [Logic] in
@[local effect] lemma sd_paramFamily :
    Can (FAM w n G c a b, mapper₂ w
      (fun l (x : Param c a b w.K) => paramFamily l x)) := by
  eff_intro' w n G c a b Γ l x
  eff_change sd Γ ((fun i j => ((l i).1,x.1 i j)), x.2.1)
  acf_eff

@[local effect] lemma sd_word :
    Can (FAM w n G c a b, INPUT N : ℕ,
      mapper₂ w (fun (f : Family c a b w.K) x => f.wordN N x)) := by
  unfold Family.wordN Family.word Family.slot row seqProd
  acf_eff

@[local effect] lemma sd_unitize :
    Can (ALL w : World, mapper w (unitize (K := w.K))) := by
  eff_intro' w Γ t
  acf_via makeUnit t t⁻¹
  · acf_eff
  · by_cases ht : t = 0
    · simp [makeUnit, ht, unitize]
    · exact (makeUnit_val (Units.mk0 t ht)).trans (dite_eq_right ht).symm

@[local effect] lemma sd_script :
    Can (FAM w n G c a b, INPUT N : ℕ,
      ALL (Γ : Scene w) (f : Family c a b w.K) (T : GL (Fin b) w.K), ALL x,
        arity Γ ⟶ₑ sd Γ f ⟶ₑ sd Γ T ⟶ₑ sd Γ x ⟶ₑ sd Γ (script f T N x)) := by
  unfold script decoded parse
  acf_eff

@[local effect] lemma sd_double :
    Can (FAM w n G c a b, INPUT N : ℕ,
      ALL (Γ : Scene w) (f : Family c a b w.K) (T : GL (Fin b) w.K), ALL P,
        arity Γ ⟶ₑ sd Γ f ⟶ₑ sd Γ T ⟶ₑ sd Γ P ⟶ₑ
        sd Γ (double (principal P) (script f T N))) := by
  unfold double principal plane
  acf_eff

variable [LW.Toolkit]
attribute [local effect] LW.Toolkit.sd_cert

@[local effect] lemma sd_testAt :
    Can (FAM w n G c a b, INPUT (L N d e : ℕ),
      mapper₂ w (fun (f : Family c a b w.K) T => TestAt f T L N d e)) := by
  unfold TestAt
  acf_eff

@[local effect] lemma sd_test :
    Can (FAM w n G c a b, INPUT L : ℕ,
      mapper₂ w (fun (f : Family c a b w.K) T => Test f T L)) := by
  unfold Test
  acf_eff

@[local effect] lemma sd_pass :
    Can (FAM w n G c a b, ALL [NeZero b], INPUT L : ℕ,
      mapper₂ w (fun l (x : Param c a b w.K) => Pass l L x)) := by
  unfold Pass
  acf_eff

@[local effect] lemma sd_uniform :
    Can (FAM w n G c a b, ALL [NeZero b],
      INPUT (L : ℕ) (l : Fin a → Cochar (Fin c.m) qbar),
        constSym w (Uniform c b l L w)) := by
  unfold Uniform
  acf_eff

/-! ### Effective transfer -/

attribute [local instance] tameLevel_ne

variable [Transfer] [TangentTheory] [MaximalCoverTheory]

/-- Given labels, effectively bound primes for validity of
the finite-field estimate certificates. -/
public theorem uniform_algorithm :
    Can (ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n], finData n ⟶ₑ
      INPUT (G : Model n) (c : Cover G) (a d : ℕ)
        (l : Fin a → Cochar (Fin c.m) qbar),
      ALL [NeZero d] (μ : Cochar n qbar) (μ' : Cochar (Fin c.m) qbar)
        (_ : Generating G μ) (_ : c.IsMaximal μ) (_ : c.IsLift μ μ') (_ : IsOrbit μ' l),
      FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → 3 ≤ p.val ∧
        ∃ L, 10 * L < p.val ∧ ∀ ι, Uniform c d l L (World.residue p ι)) := by
  eff_intro' n G c a d l μ μ' hg hc hu hl
  eff_obtain L hL : FIND L : ℕ, Uniform c d l L World.complex
  · eff_search
    · refine Transfer.compactness _ ?_ ?_ ?_ (pass_complex hg hc hu hl)
      · eff_nested
        acf_eff
      · intro L
        eff_nested
        acf_eff
      · exact fun _ _ h _ h' hv => (h' hv).mono h
    · eff
    · eff_intro L
      eff_apply can_semi_of_decide
      eff_apply Transfer.decide
      acf_eff
  eff_obtain b hb := Transfer.spread (Uniform c d l L)
  · acf_eff
  eff_use max (max 2 (10 * L)) b
  · eff
  · intro p hp
    obtain ⟨⟨hp,hL'⟩,hb'⟩ := (max_lt_iff.trans (and_congr_left' max_lt_iff)).mp hp
    exact ⟨hp,L,hL',fun ι => (hb p hb' ι).mp hL⟩

variable [OrbitAlgorithm]

/-- Effective residual generation. -/
public theorem assemblyStep : ResidualAlgorithm := by
  constructor
  eff_intro' n G μ c μ' hg hc hu
  eff_obtain a (ha) := OrbitAlgorithm.can (Fin c.m) μ'
  · eff
  · eff
  eff_obtain l hl := ha eff_snd
  eff_obtain b hb := uniform_algorithm n G c a (tameLevel n) l μ μ' hg hc hu hl
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use b
  · eff
  · intro K ρ p hp hρ hc' ht hd
    obtain ⟨hp,L,hL,h⟩ := hb p hp
    let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
    exact residual_of_uniform hp hρ hc' ht hd hl hL (h ι)

end OAI.NumberTheory.Transcendence.MumfordTate.J.Residual

/-! ### Effective quadratic (and other fixed degree) density

Simple consequence of the equation certificates from §E. Use ACF again
to spread vanishing of the certificate's equations on our fixed model.
This avoids requiring the model equations to give the full relations ideal.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.RBAlgorithm
open Matrix Arith.Local ACF Groups Effective MvPolynomial

section
variable {n : Type} [Fintype n] [DecidableEq n] {G H : Model n}
  {K : IntermediateField ℚ ℂ} {ρ : GK K →* GL n ZHat} {d r : ℕ}

theorem eqns (hg : G.pts ℂ = (E.piGroup ρ : Set (GL n ℂ)))
    (h : E.EquationsCert ρ d r H.eqns) :
    G.pts ℂ ⊆ H.pts ℂ := by
  rw [hg]
  intro x hx f hf
  refine mem_GLRelations.mp ((h.span (FaithfulSMul.algebraMap_injective _ _) f).mp ?_).2 x hx
  refine Submodule.subset_span ⟨f,hf,?_⟩
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _,
    MvPolynomial.map_id]

theorem residual (h : E.EquationsCert ρ d r H.eqns)
    (p : Nat.Primes) (hp : r < p.val) (hs : G.pts (kbar p) ⊆ H.pts (kbar p)) :
    RB G ρ p d := by
  intro f hd hv x hx
  have hf := (h.residual_span p (Nat.not_dvd_of_pos_of_lt h.d_pos hp) f).mpr ⟨hd,hv⟩
  clear hd hv
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨g,hg,rfl⟩
    rw [eval_map]
    exact hs hx g hg
  | zero => exact map_zero _
  | add _ _ _ _ i j => rw [map_add, i, j, add_zero]
  | smul _ _ _ i => simp [i]

end

public theorem assemblyStep [Transfer] [Logic] : RBAlgorithm := by
  constructor
  eff_intro' n G K ρ hg +h d
  eff_obtain z hz := h d
  · eff
  let H : Model n := ⟨z.2⟩
  eff_have : getE H
  · eff
  eff_obtain b hb := Transfer.spread (fun w => G.pts w.K ⊆ H.pts w.K)
  · acf_eff
  eff_use max b z.1
  · eff
  · intro p hp
    let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
    exact residual (H := H) hz p (max_lt_iff.mp hp).2
      ((hb p (max_lt_iff.mp hp).1 ι).mp (eqns hg hz))

end OAI.NumberTheory.Transcendence.MumfordTate.J.RBAlgorithm

/-! ### Computing an orbit of cocharacter data

By the effective Galois orbit on qbar tuples. -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.OrbitAlgorithm
open Effective Matrix

section
variable {n : Type} [Fintype n] [DecidableEq n] (s : List (n × n))

def entries (μ : Cochar n qbar) : List qbar :=
  s.map (fun i => μ.2.val i.1 i.2)

theorem entries_map (μ : Cochar n qbar) (σ : GQ) :
    (entries s μ).map σ = entries s (μ.map σ.toRingHom) := List.map_map

theorem ext (hs : ∀ i, i ∈ s) {μ ν : Cochar n qbar}
    (hw : μ.1 = ν.1) (he : entries s μ = entries s ν) : μ = ν :=
  Prod.ext hw (Units.ext (Matrix.ext fun i j =>
    List.map_eq_map_iff.mp he (i,j) (hs _)))

open Classical in
theorem test (hs : ∀ i, i ∈ s) (μ : Cochar n qbar) {r : ℕ}
    (l : Fin r → Cochar n qbar) (t : Finset (List qbar))
    (ht : ∀ x, x ∈ t ↔ ∃ σ : GQ, (entries s μ).map σ = x) :
    (∀ i, (l i).1 = μ.1) ∧ Finset.univ.image (fun i => entries s (l i)) = t ↔ IsOrbit μ l := by
  simp only [Finset.ext_iff,Finset.mem_image,Finset.mem_univ,true_and,ht,entries_map]
  constructor
  · rintro ⟨hw,h⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      obtain ⟨σ,hσ⟩ := (h _).mp ⟨i,rfl⟩
      exact ⟨σ, ext s hs (hw i).symm hσ⟩
    · rintro _ ⟨σ,rfl⟩
      obtain ⟨i,hi⟩ := (h _).mpr ⟨σ,rfl⟩
      exact ⟨i, ext s hs (hw i) hi⟩
  · intro hl
    refine ⟨hl.weights, fun _ => ?_⟩
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨σ,hσ⟩ := hl.exists_conj i
      exact ⟨σ,congrArg _ hσ⟩
    · rintro ⟨σ,rfl⟩
      obtain ⟨i,hi⟩ := hl.exists_index σ
      exact ⟨i,congrArg _ hi⟩

end

public theorem assemblyStep [GQOrbit] : OrbitAlgorithm := by
  constructor
  eff_intro' n μ
  eff_obtain s hs : listAll (n × n)
  · eff
  eff_have : getE (entries s)
  · unfold entries
    eff
  eff_obtain t ht := GQOrbit.orbit (entries s μ)
  · eff
  eff_obtain z hz : FIND z : Σ r, Fin r → Cochar n qbar, IsOrbit μ z.2
  · eff_search
    · obtain ⟨r,l,h⟩ := μ.exists_isOrbit
      exact ⟨⟨r,l⟩,h⟩
    · eff
    · eff_intro z
      rw [← test s hs μ z.2 t ht]
      eff
  eff_use z.1
  eff_split
  · eff
  · eff_use z.2
    · eff
    · exact hz

end OAI.NumberTheory.Transcendence.MumfordTate.J.OrbitAlgorithm
