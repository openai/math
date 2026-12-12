module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSearch
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameSpecAlgo
public import OAI.NumberTheory.Transcendence.Arith.Local.UnramAlgorithm
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar

/-! # Effective PD-integrality for geometric systems

Given period data on a geometric system, we compute the integrality
parameters needed in Paper 1 §J. In the period matrix of an anchor,
`tate` below is an inverse coordinate; by a determinant argument,
all direct coordinates can be expressed from inverse coordinates by
polynomials, with denominator a power of `tate`.

So we find an anchor and an expression of all the system's period
matrix coordinates in terms of the anchor inverse coordinates,
up to multiplying by a power of `tate`. The expression holds on the
p-adic side too by G. The anchor inverse coordinates are the ones
with effective denominators in all jets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Anchor.Jet

open Matrix Groups Deep MumfordTate Arith.Local

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- Tate period read on a matrix with anchor shape. -/
def tate (y : GL (n ⊕ Unit) ℂ) : ℂ :=
  y⁻¹.val (.inr ()) (.inr ())

abbrev Polys (m n : Type) :=
  Bool × m × m → MvPolynomial (n × n) qbar

def Expresses (N : ℕ) (f : Polys m (n ⊕ Unit)) (x : GL m ℂ) (y : GL (n ⊕ Unit) ℂ) : Prop :=
  ∀ i, tate y ^ N * glEntries x i = MvPolynomial.aeval
    (fun j => y⁻¹.val j.1 j.2) (f i)

private lemma entries_of_inv {S : Subalgebra qbar ℂ} {y : GL n ℂ}
    (hi : ∀ i j, y⁻¹.val i j ∈ S) (hd : y.val.det ∈ S) :
    ∀ i j, y.val i j ∈ S := by
  let A : Matrix n n S := of fun i j => ⟨_,hi i j⟩
  let g := S.val.toRingHom
  have hA : g.mapMatrix A = y⁻¹.val := rfl
  have hu : IsUnit A := by
    apply (isUnit_iff_isUnit_det A).mpr
    refine isUnit_iff_exists_inv.mpr ⟨⟨_,hd⟩,?_⟩
    apply Subtype.ext
    change g A.det * y.val.det = 1
    rw [g.map_det, hA, ← det_mul, ← Units.val_mul, inv_mul_cancel]
    simp
  have hy : GeneralLinearGroup.map g hu.unit = y⁻¹ := Units.ext hA
  rw [← inv_inv y, ← hy, ← map_inv]
  exact fun i j => (hu.unit⁻¹.val i j).property

variable {K : IntermediateField ℚ ℂ} [NumberField K]

lemma exists_expresses [RatGenMHS] [RegularMu]
    {X : Sys K m} {Y₀ : Sys K n} {t : Sys K Unit}
    (ht : Round.PositiveTate t RI.hod)
    (hy : (Y₀.sum t).ComparisonResults)
    (hx : X.GeneratedBy (Y₀.sum t)) :
    ∃ N f, Expresses N f X.P (Y₀.sum t).P := by
  let y := (Y₀.sum t).P
  let S := Algebra.adjoin qbar (Set.range fun j : (n ⊕ Unit) × (n ⊕ Unit) => y⁻¹.val j.1 j.2)
  have hi i j : y⁻¹.val i j ∈ S := Algebra.subset_adjoin ⟨(i,j),rfl⟩
  have hm : tate y ∈ S := hi _ _
  let R := S.saturation (.powers (tate y)) (Submonoid.powers_le.mpr hm)
  have hl : S ≤ R := Subalgebra.le_saturation

  have hd : y.val.det ∈ R := by
    obtain ⟨z,c,_,h⟩ := Round.exists_det_formula Y₀ ht hy.mhs hy.period
    rw [h _ (subset_zClosureOver (Set.mem_singleton _))]
    refine mul_mem (R.algebraMap_mem _) ?_
    have h1 : tate y * Round.tau (.inr ()) y = 1 := by
      rw [tate, show y = glSum (Y₀.P,t.P) from rfl]
      rw [← map_inv]
      change Round.tau _ (glSum _) * _ = _
      rw [← Round.tau_glSum_mul, ← map_mul, inv_mul_cancel, map_one]
      simp [Round.tau]
    have hv : Round.tau (.inr ()) y ∈ R :=
      ⟨_,Submonoid.mem_powers _,h1.symm ▸ one_mem S⟩
    cases z with
    | ofNat a => exact pow_mem hv _
    | negSucc a =>
      rw [zpow_negSucc, ← inv_pow, ← eq_inv_of_mul_eq_one_left h1]
      exact pow_mem (hl hm) _

  let R' : Subalgebra K ℂ :=
    { R with algebraMap_mem' := fun x => R.algebraMap_mem ⟨_,nf_le_qbar K x.property⟩ }
  have hx' : matrixAlg K X.P ≤ R' :=
    hx.matrixAlg_le.trans (matrixAlg_le_iff.mpr
      ⟨entries_of_inv (fun i j => hl (hi i j)) hd, fun i j => hl (hi i j)⟩)
  have hN i : ∃ N : ℕ, tate y ^ N * glEntries X.P i ∈ S := by
    have : glEntries X.P i ∈ R := by
      apply hx'
      rcases i with ⟨(_ | _),a,b⟩
      · exact matrixAlg_mem _ _ _ _
      · exact matrixAlg_inv_mem _ _ _ _
    obtain ⟨_,⟨N,rfl⟩,h⟩ := this
    exact ⟨N,h⟩
  choose N hN using hN
  refine ⟨Finset.univ.sup N,?_⟩
  suffices ∀ i, ∃ f : MvPolynomial ((n ⊕ Unit) × (n ⊕ Unit)) qbar,
      tate y ^ Finset.univ.sup N * glEntries X.P i =
        MvPolynomial.aeval (fun j => y⁻¹.val j.1 j.2) f from Classical.skolem.mp this
  intro i
  have hg : tate y ^ Finset.univ.sup N * glEntries X.P i ∈ S := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := N) (Finset.mem_univ i))
    rw [hk, add_comm, pow_add, mul_assoc]
    exact mul_mem (pow_mem hm _) (hN i)
  rw [show S = _ from Algebra.adjoin_range_eq_range_aeval ..] at hg
  obtain ⟨f,hf⟩ := hg
  exact ⟨f,hf.symm⟩

open MvPolynomial in
omit [NumberField K] in
lemma Expresses.pp {X : Sys K m} {Y : Sys K (n ⊕ Unit)}
    {N f} (h : Expresses N f X.P Y.P)
    (ht : (X.sum Y).TorsorComparison)
    (p ι) : Expresses N f (X.pp p ι) (Y.pp p ι) := by
  intro i
  let r (j : (n ⊕ Unit) × (n ⊕ Unit)) :
      Bool × (m ⊕ (n ⊕ Unit)) × (m ⊕ (n ⊕ Unit)) := (true,.inr j.1,.inr j.2)
  let q :=
    MvPolynomial.X (r (.inr (),.inr ())) ^ N *
      MvPolynomial.X (i.1,.inl i.2.1,.inl i.2.2) - rename r (f i)
  have eval (x : GL m ℂ) (y : GL (n ⊕ Unit) ℂ) :
      aeval (glEntries (glSum (x,y))) q = 0 ↔
      tate y ^ N * glEntries x i = aeval (fun j => y⁻¹.val j.1 j.2) (f i) := by
    unfold q
    rw [map_sub, sub_eq_zero, map_mul, map_pow, aeval_X, aeval_X, aeval_rename]
    rcases i with ⟨(_ | _),a,b⟩ <;> rfl
  have hmem := ht.pp_mem p ι
  rw [ht.locus_qbar, RSys.sum_pp, RSys.sum_P] at hmem
  rw [← eval]
  apply hmem q
  simp only [mem_GLRelations, Set.mem_singleton_iff, forall_eq, eval]
  exact h i

open Round

lemma clean {p : Nat.Primes} (ι : qbar →+* Qpbar p) (x : qbar)
    (h : ‖ι x‖ ≤ 1 ∧ ι x ∈ unram p) (L : ℕ) :
    (x : ℂ) ∈ jetRing p ι L :=
  ⟨_, BD.jetInt_unram _ ⟨⟨_,h.2⟩,h.1⟩, pEmbedAlg_ι _ _ _⟩

lemma can_clean [UnramAlgorithm] : Can (
    ALL (I : Type) [ERep I], listAll I ⟶ₑ INPUT f : I → qbar,
    FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
      ∀ ι L i, (f i : ℂ) ∈ jetRing p ι L) := by
  eff_intro I _ e f
  eff_obtain l hl := e
  eff_obtain b hb := UnramAlgorithm.coefficients (l.map f)
  · eff
  eff_use b
  · eff
  exact fun p hp ι L i => clean _ _ (hb _ hp _ _ (List.mem_map.mpr ⟨_,hl i,rfl⟩)) _

lemma jetOk {pp : PP} [Rich pp]
    {X : Sys K m} (hx : Geometric pp K X) (hd : X.IsDeRham)
    {a : ProperAnchor} {N L D : ℕ} {f : Polys m a.idx}
    (h : Expresses N f X.P (a.sys pp K).P)
    (hD : JetDenom (a.frame.anchor pp) L D) {p : Nat.Primes}
    (hinv : ∀ ι, (D : ℂ)⁻¹ ∈ jetRing p ι L)
    (hc : ∀ ι i j, j ∈ (f i).support → algebraMap qbar ℂ ((f i).coeff j) ∈ jetRing p ι L) :
    J.JetOk X N L p := by
  intro ι
  let e := tateCycloCp p ι
  refine ⟨e, fun i => ?_⟩
  have H := h.pp (compared_sum hx a).period p ι i
  have ht : tate ((a.sys pp K).pp p ι) = pEmbed p ι (- BD.t e) :=
    a.frame.anchor_tHere pp p ι
  have hg : pEmbed p ι (glEntries (X.ppD p ι) i) = glEntries (X.pp p ι) i := by
    rw [← hd.map_ppD]
    rcases i with ⟨(_ | _),x,y⟩ <;> rfl
  have hm : pEmbed p ι ((- BD.t e) ^ N * glEntries (X.ppD p ι) i) ∈ jetRing p ι L := by
    rw [map_mul, map_pow, hg, ← ht, H]
    refine MvPolynomial.eval₂_mem (hc ι i) (fun j => ?_)
    have hne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.1.ne'
    simpa only [inv_mul_cancel_left₀ hne] using! mul_mem (hinv ι) (hD.2 p ι j.1 j.2)
  obtain ⟨x,hx,hx'⟩ := hm
  rw [(pEmbed p ι).injective hx'] at hx
  simpa [← mul_assoc, ← mul_pow] using mul_mem (pow_mem (neg_mem (one_mem (BD.jetInt p L))) N) hx

variable [RatGenMHS] [RegularMu] [Toolkit] (pp : PP) [Rich pp]

open scoped KZScope PeriodScope

lemma can_express : Can (
    EGEO pp K m X,
    FIND d : Σ a : ProperAnchor, ℕ × Polys m a.idx,
      Expresses d.2.1 d.2.2 X.P (d.1.sys pp K).P) := by
  eff_intro' K m X hx
  eff_search
  · obtain ⟨a,ha⟩ := Rich.generated hx
    have := compared (Rich.proper (pp := pp) a K)
    rw [ProperAnchor.sys, Cell.Frames.anchor, RSys.base_sum] at this ha
    obtain ⟨N,f,h⟩ := exists_expresses (by exact Cell.Frames.dualTate_pos) this ha
    exact ⟨⟨a,N,f⟩,h⟩
  · unfold Polys
    eff
  · unfold Expresses tate
    eff

theorem algorithm [ArtinKit] [Geo.DRComparison] [pp.Basic] [PPDenom pp]
    [UnramAlgorithm] (hdr : AllSys (Geometric pp) (fun _ _ _ _ _ X => X.IsDeRham)) :
    J.JetAlgorithm (Geometric pp) := by
  apply sysReduction
  eff_intro' K m X hx
  eff_obtain d h := (can_express pp) K m X hx
  · eff
  · eff
  · eff
  eff_use d.2.1
  eff_split
  · eff
  eff_intro L
  eff_obtain D hD : FIND D, JetDenom (d.1.frame.anchor pp) L D
  · eff_apply (can_jet pp) _ _ _ _ d.1.integral L <;> eff
  eff_obtain b hb := can_clean Unit (fun _ => (D : qbar)⁻¹)
  · eff
  · eff
  eff_obtain c hc := can_clean (Σ i, (d.2.2 i).support)
    (fun x => (d.2.2 x.1).coeff x.2)
  · eff
  · eff
  eff_use max b c
  · eff
  intro p hp
  obtain ⟨hp,hp'⟩ := max_lt_iff.mp hp
  exact jetOk hx (hdr X hx) h hD (fun ι => by simpa using hb p hp ι L ())
    (fun ι i j hj => hc p hp' ι L ⟨i,j,hj⟩)

end OAI.NumberTheory.Transcendence.Effective.Anchor.Jet
