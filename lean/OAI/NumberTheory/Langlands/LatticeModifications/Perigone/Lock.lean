module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
public import OAI.NumberTheory.Langlands.LatticeModifications.Galaxy.Disc

/-!
# Joint horizontal level

`galaxy`: finite extension at a common horizontal level. Relative
to any unary level (horizontal assay), can introduce an extra open
level to obtain finitely many conjugates and the resulting descent.
On that extra chart the conjugates are exactly induced by the
original level subgroup.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Perigone

open FundamentalCurve WireSys

variable {B : Base} {T : Tower B} (M R : T.Lock)

/-- The level simultaneously incorporating M and R. -/
def joint : T.Lock where
  H := M.H ⊓ R.H
  normal := by
    let := M.normal
    let := R.normal
    infer_instance
  closed := M.closed.inter R.closed

variable [B.R.NeutralTensor]

def peek : R.unary.Emb (joint M R).unary :=
  Sub.inclusion (T.atLevel_anti (by exact inf_le_right))

def lit : M.unary.Emb (joint M R).unary :=
  Sub.inclusion (T.atLevel_anti (by exact inf_le_left))

def beam : (joint M R).unary.RightAct M.H :=
  (joint M R).unaryAct.comp ((MonoidHom.inr (Multiplicative ℝ) T.K).comp M.H.subtype)

lemma lit_fixed (k : M.H) :
    ((beam M R).act k).comp (lit M R) = lit M R :=
  Emb.ext fun x =>
    (joint M R).unarySub.incl.injective (M.mem_unarySub.mp x.property k k.property)

lemma beam_fin (hr : IsOpen (R.H : Set T.K)) :
    ∃ (n : ℕ) (f : Fin n → M.H), ∀ k, ∃ i, (beam M R).act k = (beam M R).act (f i) := by
  let U (l : M.H) : Set T.K := {k | k * l.val⁻¹ ∈ R.H}
  have ho (l) : IsOpen (U l) := hr.preimage (continuous_mul_const _)
  obtain ⟨s, hs⟩ := M.closed.isCompact.elim_finite_subcover U ho (fun k hk =>
    Set.mem_iUnion.mpr ⟨⟨k,hk⟩, by simp [U]⟩)
  let e := Fintype.equivFin s
  refine ⟨_, fun i => (e.symm i).val, fun k => ?_⟩
  obtain ⟨l,lmem,hkl⟩ := Set.mem_iUnion₂.mp (hs k.property)
  refine ⟨e ⟨l,lmem⟩, ?_⟩
  simp only [e.symm_apply_apply]
  have hm : (k * l⁻¹).val ∈ (joint M R).H := ⟨(k * l⁻¹).property,hkl⟩
  rw [← show k * l⁻¹ * l = k by simp, RightAct.act_mul]
  refine Emb.ext fun x => congrArg ((beam M R).act l).app ?_
  exact (joint M R).unarySub.incl.injective
    ((joint M R).mem_unarySub.mp x.property _ hm)

variable {n : ℕ} (f : Fin n → M.H)
  (hf : ∀ k, ∃ i, (beam M R).act k = (beam M R).act (f i))
include hf

lemma span {X} (x : (joint M R).unary.pred X) :
    ∃ y, lit M R y = Finset.univ.sup fun i => (beam M R).act (f i) x := by
  let z := Finset.univ.sup fun i => (beam M R).act (f i) x
  have hle (l) : (beam M R).act l x ≤ z := by
    obtain ⟨i,hi⟩ := hf l
    rw [hi]
    exact Finset.le_sup (f := fun i => (beam M R).act (f i) x) (Finset.mem_univ _)
  have hfix (k) : (beam M R).act k z = z := by
    refine (eq_of_le_of_rk_ge (Finset.sup_le fun i _ => ?_) ((beam M R).act k |>.rk_app z).le).symm
    convert ((beam M R).act k).app_le_app.mpr (hle (f i * k⁻¹)) using 1
    rw [← Emb.comp_app, ← RightAct.act_mul, inv_mul_cancel_right]
  refine ⟨⟨(joint M R).unarySub.incl z, M.mem_unarySub.mpr fun k hk => ?_⟩,
    (joint M R).unarySub.incl.injective rfl⟩
  exact congrArg (joint M R).unarySub.incl.app (hfix ⟨k,hk⟩)

def ofBeam : Galaxy M.unary (joint M R).unary where
  inc := lit M R
  n := n
  twirl i := (beam M R).act (f i)
  read i := (beam M R).act (f i)⁻¹
  stable i := lit_fixed M R _
  whole := by
    obtain ⟨i,hi⟩ := hf 1
    exact ⟨i, by rw [← hi, RightAct.act_one]⟩
  broad := span M R f hf
  source i := by rw [← RightAct.act_mul, mul_inv_cancel, RightAct.act_one]

omit hf

/-- Build a finite galaxy off M using any auxiliary open level R.
The hull operation of the galaxy therefore computes the least upper
descent: the smallest cut above a given joint-level cut which belongs
to the original level M. -/
def galaxy (hr : IsOpen (R.H : Set T.K)) : Galaxy M.unary (joint M R).unary :=
  ofBeam M R _ (beam_fin M R hr).choose_spec.choose_spec

theorem galaxy_twirl (hr : IsOpen (R.H : Set T.K)) (i) :
    ∃ k : M.H, (galaxy M R hr).twirl i = (beam M R).act k :=
  ⟨(beam_fin M R hr).choose_spec.choose i, rfl⟩

theorem galaxy_twirl_surj (hr : IsOpen (R.H : Set T.K)) (k : M.H) :
    ∃ i, (galaxy M R hr).twirl i = (beam M R).act k := by
  obtain ⟨i,e⟩ := (beam_fin M R hr).choose_spec.choose_spec k
  exact ⟨i,e.symm⟩

theorem beam_peek (k : M.H) :
    ((beam M R).act k).comp (peek M R) = (peek M R).comp (R.unaryAct.act (1,k)) :=
  rfl

theorem galaxy_peek (hr : IsOpen (R.H : Set T.K)) (i) :
    ∃ k : T.K, k ∈ M.H ∧
      ((galaxy M R hr).twirl i).comp (peek M R) = (peek M R).comp (R.unaryAct.act (1,k)) := by
  obtain ⟨k,e⟩ := galaxy_twirl M R hr i
  exact ⟨k,k.property,by rw [e,beam_peek]⟩

theorem galaxy_peek_surj (hr : IsOpen (R.H : Set T.K)) (k : T.K) (hk : k ∈ M.H) :
    ∃ i, ((galaxy M R hr).twirl i).comp (peek M R) =
      (peek M R).comp (R.unaryAct.act (1,k)) := by
  obtain ⟨i,e⟩ := galaxy_twirl_surj M R hr ⟨k,hk⟩
  exact ⟨i,by rw [e,beam_peek]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Perigone
