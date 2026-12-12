module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverDescent
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Symbolic
public import OAI.NumberTheory.Transcendence.MumfordTate.J.OrbitSpec
public import OAI.NumberTheory.Transcendence.Eff.GLEliminate
import OAI.NumberTheory.Transcendence.Eff.Quot
import OAI.NumberTheory.Transcendence.Groups.Affine.IrredCert

/-!
# Algorithm for the maximal cover

Search for a model and verify maximality by positive incidence
certificate (surjective word, irreducible self-incidence on a
shrunken source). The latter can itself be verified by
finite-dimensional tests via `Groups.IrredCert`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Cover

open Groups Matrix Effective MvPolynomial Set

variable {N M : ℕ}

abbrev V (N M : ℕ) := Fin M × Fin N × Bool

def pack (x : Fin M → Fin N → ℂˣ) (i : V N M) : ℂ :=
  if i.2.2 then x i.1 i.2.1 else ((x i.1 i.2.1)⁻¹ : ℂˣ)

lemma pack_ind : ZInducing (pack (N := N) (M := M)) := by
  let q (x : V N M → ℂ) i j := (x (i,j,true), x (i,j,false))
  apply ZInducing.of_comp (g := q)
  · exact zInducing_piMap fun _ => zInducing_piMap fun _ => zInducing_units
  · unfold pack
    rw [regular_pi_iff]
    intro i
    split <;> fun_prop
  · unfold q; fun_prop

abbrev Source (N M : ℕ) := Fin M → Fin N → ℂˣ

def packSq (x : Source N M × Source N M) (i : Bool × V N M) : ℂ :=
  if i.1 then pack x.1 i.2 else pack x.2 i.2

lemma packSq_ind : ZInducing (packSq (N := N) (M := M)) := by
  let q (x : Bool × V N M → ℂ) := (fun i => x (true,i), fun i => x (false,i))
  apply ZInducing.of_comp (g := q)
  · exact pack_ind.prodMap pack_ind
  · unfold packSq
    rw [regular_pi_iff]
    intro i
    split
    · exact (pack_ind.regular.comp regular_fst).apply _
    · exact (pack_ind.regular.comp regular_snd).apply _
  · unfold q; fun_prop

def chart (p : MvPolynomial (V N M) ℂ) : Set (Source N M) :=
  {x | eval (pack x) p ≠ 0}

lemma chart_open (p : MvPolynomial (V N M) ℂ) : ZOpen (chart p) :=
  ((pack_ind.regular.mv_eval p).zClosed_eq regular_const).compl

variable {Y : Type}

def SquareCert (f : Source N M → Y) (a d b : ℕ) : Prop :=
  ∃ p : MvPolynomial (V N M) ℂ, p.totalDegree ≤ a ∧ (chart p).Nonempty ∧
    IrredCert (packSq '' fiberSquare f (chart p)) d b

lemma squareCert_iff [Preaffine Y] [Affine Y] {f : Source N M → Y} (hf : Regular f) :
    (∃ u, ZOpen u ∧ u.Nonempty ∧ ZIrreducible (fiberSquare f u)) ↔
      ∃ a d b, SquareCert f a d b := by
  constructor
  · rintro ⟨u,hu,⟨x,hx⟩,hi⟩
    obtain ⟨c,hc,hcu⟩ := hu.exists_coord hx
    obtain ⟨p,hp⟩ := pack_ind.regular_iff_polynomial.mp (regular_coord c)
    rw [← hp] at hc
    have le : chart p ⊆ u := by simpa [chart,hp] using hcu
    have op : ZOpen (chart p ×ˢ chart p) :=
      ((chart_open p).preimage regular_fst).inter ((chart_open p).preimage regular_snd)
    have eq : fiberSquare f (chart p) = fiberSquare f u ∩ (chart p ×ˢ chart p) := by
      rw [fiberSquare, fiberSquare, inter_assoc, inter_eq_self_of_subset_right (prod_mono le le)]
    have hi' : ZIrreducible (fiberSquare f (chart p)) := by
      rw [eq]
      exact hi.inter op ⟨(x,x),⟨rfl,hx,hx⟩,hc,hc⟩
    have con : ZConstructible (fiberSquare f (chart p)) :=
      ((hf.comp regular_fst).zClosed_eq (hf.comp regular_snd)).zConstructible.inter op.zConstructible
    obtain ⟨b,h⟩ := (exists_irredCert_iff (con.image packSq_ind.regular)).mpr
      ⟨hi'.image packSq_ind.regular,rfl⟩
    exact ⟨_, _, _, p, le_rfl, ⟨x,hc⟩, h⟩
  · rintro ⟨_,_,_,p,-,hp,h⟩
    exact ⟨_,chart_open p,hp,packSq_ind.zIrreducible_image.mp h.correct.1⟩

open ACF

local notation "W" => World.complex
variable [Logic]

@[local effect] lemma sd_mv_isUnit :
    Can (ALL (w : World) (I : Type) [ERep I],
      finData I ⟶ₑ mapper w (fun p : MvPolynomial I w.K => IsUnit p)) := by
  eff_intro' w I Γ p
  acf_via ∃ q, q.totalDegree ≤ 0 ∧ p * q = 1
  · acf_eff
  · apply propext
    beta_reduce
    rw [isUnit_iff_exists_inv]
    refine ⟨fun ⟨q,_,h⟩ => ⟨q,h⟩, fun ⟨q,h⟩ => ⟨q,?_,h⟩⟩
    have hn : p * q ≠ 0 := by rw [h]; exact one_ne_zero
    have hd := totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    rw [h,totalDegree_one] at hd
    omega

@[local effect] lemma sd_mv_irreducible :
    Can (ALL (w : World) (I : Type) [ERep I],
      finData I ⟶ₑ mapper w (fun p : MvPolynomial I w.K => Irreducible p)) := by
  eff_intro' w I Γ p
  eff_obtain s hs := Mv.support w Γ I p
  · eff
  let d := s.sup Finsupp.degree
  eff_have : getE d
  · unfold d; eff
  acf_via p ≠ 0 ∧ ¬IsUnit p ∧
    ∀ a, a.totalDegree ≤ d → ∀ b, b.totalDegree ≤ d → p = a*b → IsUnit a ∨ IsUnit b
  · acf_eff
  · have hd : p.totalDegree ≤ d :=
      (Mv.totalDegree_le_iff ..).mpr (fun i hi => Finset.le_sup (hs hi))
    apply propext
    constructor
    · rintro ⟨hne,h,u⟩
      refine ⟨h,fun {a b} e => ?_⟩
      rw [e] at hne hd
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hd
      exact u a (by omega) b (by omega) e
    · exact fun hp => ⟨hp.ne_zero,hp.not_isUnit,fun _ _ _ _ h => hp.isUnit_or_isUnit h⟩

@[local effect] lemma sd_linearProj :
    Can (ALL (I K : Type) [Fintype I] [ERep I] [ERep K],
      finData I ⟶ₑ finData K ⟶ₑ mapper₂ W (@linearProj I _ K)) := by
  unfold linearProj dotProduct
  acf_eff

@[local effect] lemma sd_irredCert :
    Can (ALL (I : Type) [Fintype I] [ERep I], finData I ⟶ₑ
      INPUT d b : ℕ, mapper W (fun s : Set (I → ℂ) => IrredCert s d b)) := by
  unfold IrredCert
  acf_eff

local macro "B " n:ident ", " b:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n], finData $n ⟶ₑ $b)

@[local effect] lemma sd_word :
    Can (B n, INPUT (N M : ℕ) (v : Fin N → Cochar n qbar),
      mapper W (wordPow (algWord v) M)) := by
  unfold wordPow algWord seqProd Cochar.base
  acf_eff

@[local effect] lemma sd_pack :
    Can (INPUT N M : ℕ, mapper W (@pack N M)) := by
  unfold pack
  acf_eff

@[local effect] lemma sd_packSq :
    Can (INPUT N M : ℕ, mapper W (@packSq N M)) := by
  unfold packSq
  acf_eff

@[local effect] lemma sd_chart :
    Can (INPUT N M : ℕ, mapper W (@chart N M)) := by
  unfold chart
  acf_eff

@[local effect] lemma sd_fiberSquare :
    Can (B n, INPUT (N M : ℕ) (v : Fin N → Cochar n qbar),
      mapper W (fiberSquare (wordPow (algWord v) M))) := by
  eff_intro' n N M v Γ u
  acf_via {x | wordPow (algWord v) M x.1 = wordPow (algWord v) M x.2 ∧ x.1 ∈ u ∧ x.2 ∈ u}
  · acf_eff
  · rfl

@[local effect] lemma sd_squareCert :
    Can (B n, INPUT (N M : ℕ) (v : Fin N → Cochar n qbar) (a d b : ℕ),
      constSym W (SquareCert (wordPow (algWord v) M) a d b)) := by
  unfold SquareCert
  acf_eff

@[local effect] lemma sd_base :
    Can (B n, INPUT μ : Cochar n qbar, constSym W (μ.base ℂ)) := by
  unfold Cochar.base
  acf_eff

@[local effect] lemma sd_lift :
    Can (B n, INPUT (G : Model n) (μ : Cochar n qbar) (c : Cover G)
      (ν : Cochar (Fin c.m) qbar), constSym W (c.IsLift μ ν)) := by
  eff_intro' n G μ c ν Γ
  acf_via (∀ t, (ν.base ℂ).hom t ∈ c.H.pts ℂ) ∧
    (∀ t, c.q ((ν.base ℂ).hom t) = (μ.base ℂ).hom t)
  · acf_eff
  · exact propext ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩

@[local effect] lemma sd_letters [OrbitAlgorithm] :
    Can (B n, INPUT (G : Model n) (μ : Cochar n qbar) (c : Cover G)
      (N : ℕ) (v : Fin N → Cochar (Fin c.m) qbar), constSym W (c.Letters μ v)) := by
  eff_intro' n G μ c N v Γ
  eff_obtain r (hr) := OrbitAlgorithm.can n μ
  · eff
  · eff
  eff_obtain l hl := hr eff_snd
  acf_via ∀ i, (∀ t, ((v i).base ℂ).hom t ∈ c.H.pts ℂ) ∧
    ∃ j, ∃ g ∈ G.pts ℂ, ∀ t,
      c.q (((v i).base ℂ).hom t) = g * ((l j).base ℂ).hom t * g⁻¹
  · acf_eff
  · refine propext (forall_congr' (fun i => and_congr_right (fun _ => ?_)))
    constructor
    · rintro ⟨j,h⟩
      obtain ⟨σ,eq⟩ := hl.exists_conj j
      rw [← eq] at h
      exact ⟨σ,h⟩
    · rintro ⟨σ,h⟩
      obtain ⟨j,eq⟩ := hl.exists_index σ
      exact ⟨j, by rw [eq]; exact h⟩

@[local effect] lemma semi_witness [Transfer] [OrbitAlgorithm] :
    Can (B n, INPUT (G : Model n) (μ : Cochar n qbar) (c : Cover G)
      (N M : ℕ) (v : Fin N → Cochar (Fin c.m) qbar), semi (c.Witness μ v M)) := by
  eff_intro' n G μ c N M v
  rw [Witness, squareCert_iff (regular_wordPow (regular_algWord v) M)]
  simp only [← exists_and_left]
  eff_have : INPUT a d b : ℕ, getE (c.Letters μ v ∧
      range (wordPow (algWord v) M) = c.H.pts ℂ ∧ SquareCert (wordPow (algWord v) M) a d b)
  · eff_intro' a d b
    eff_apply Transfer.decide
    acf_eff
  eff

@[local effect] lemma semi_criterion [Transfer] [EnumQbar] [OrbitAlgorithm] :
    Can (B n, INPUT (G : Model n) (μ : Cochar n qbar) (c : Cover G)
      (ν : Cochar (Fin c.m) qbar), ALL (_ : Generating G μ),
      semi (c.IsMaximal μ ∧ c.IsLift μ ν)) := by
  eff_intro' n G μ c ν hg
  eff_semi_via (∃ k : ℕ, c.IsoSize ℂ k ∧ c.IsLift μ ν) ∧
    (∃ N M, ∃ v : Fin N → _, c.Witness μ v M)
  · eff_have : INPUT k : ℕ, getE (c.IsoSize ℂ k ∧ c.IsLift μ ν)
    · eff_intro' k
      eff_apply Transfer.decide
      acf_eff
    eff
  · constructor
    · rintro ⟨⟨k,⟨h,_⟩,l⟩,N,M,v,w⟩
      refine ⟨w.isMaximal ?_ l,l⟩
      exact ⟨hg.toGood,⟨h.source,w.zConnected⟩,h⟩
    · rintro ⟨h,l⟩
      exact ⟨⟨_,⟨h.iso,rfl⟩,l⟩,h.exists_witness hg⟩

omit [Logic] in
@[local effect] lemma semi_reduced [ESATheory] [Eliminate] :
    Can (B n, INPUT G : Model n, semi G.Reduced) := by
  eff_intro' n G
  eff_obtain l hl := can_glGens_rat_of_esa n _ G.zClosed (G.definedOver.mono qbar)
  · eff
  · simp only [Model.mem_pts]
    esa_eff
  unfold Model.Reduced
  let f := MvPolynomial.map (σ := Bool × n × n) (Int.castRingHom ℚ)
  have eq : f '' {p | p ∈ G.eqns} = {p | p ∈ G.eqns.map f} := by ext; simp
  rw [eq,← hl]
  unfold f
  eff

public theorem _root_.OAI.NumberTheory.Transcendence.MumfordTate.J.MaximalCoverAlgorithm.assemblyStep
    [Transfer] [EnumQbar] [OrbitAlgorithm] [ESATheory] [Eliminate] :
    MaximalCoverAlgorithm where
  can := by
    eff_intro' n G μ hg
    eff_obtain p hp : FIND p : Σ c : Cover G, Cochar (Fin c.m) qbar,
        (p.1.IsMaximal μ ∧ p.1.IsLift μ p.2) ∧ p.1.H.Reduced
    · eff_search
      · obtain ⟨c,h,r⟩ := hg.exists_maximal
        obtain ⟨ν,l⟩ := h.lifts
        exact ⟨⟨c,ν⟩,⟨h,l⟩,r⟩
      · eff
      · eff
    eff_use p.1
    eff_split
    · eff
    eff_use p.2
    · eff
    · exact ⟨hp.1.1,hp.1.2,hp.2⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.Cover
