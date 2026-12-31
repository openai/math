module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Trial.Accurate
public import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-!
# Payment by blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open ArithmeticIntersections Arith Duration EN

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)

namespace Trial

variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
  [(B.prime p).Central]
variable (a : Trial w) (t : w.Tree) (τ : a.Times)

def EvenSize (s : w.B → a.I → ℝ) :=
  ∀ b, Tendsto (fun i => s b i / (a.r b).quota ⊤ (w.badges b) i) a.U.f (nhds 1)

abbrev sublot (b : w.B) := (a.r b).lot ⊤ (w.badges b)

/-- Block rebates high and low are of nearly the same size,
and receipts issue at the width ceiling. -/
def Receipts :=
  ∃ l u, a.EvenSize l ∧ a.EvenSize u ∧
    ∀ n b, ∀ᶠ i in a.U.f, ∀ x, a.Allows n i x →
      ∀ e : EncoreSeat (B.prime p),
        (a.r b).Loud (vox f e) ⊤ (w.badges b) i (x b) ∧
        Pays f e (a.W i) (a.block f τ i x b)
          (a.partCut (vox f e) i x b) (l b i) (u b i)

variable {a f τ}

omit [HaveSys] [GenericKit] [VelocityKit] in
lemma EvenSize.total {s} (hs : a.EvenSize s) :
    Tendsto (fun i => (∏ b, s b i) / a.mass i) a.U.f (nhds 1) := by
  have : Tendsto (fun i => ∏ b, s b i / (a.r b).quota ⊤ (w.badges b) i)
      a.U.f (nhds (∏ _b : w.B, (1:ℝ))) :=
    tendsto_finsetProd _ fun b _ => hs b
  simpa only [mass, Station.quota_eq, Reserve.top_mass, Finset.prod_div_distrib,
    Finset.prod_const_one] using this

lemma Receipts.accurate (h : a.Receipts f τ)
    (vox_rank : ∀ e : EncoreSeat (B.prime p), (vox f e).RankLaw)
    (conv : ∀ e : EncoreSeat (B.prime p), (FB.system e.C).Convolution) :
    a.Accurate f t τ := by
  obtain ⟨l,u,hl,hu,receipts⟩ := h
  intro δ pos le n
  have lot : a.EvenSize a.sublot := fun b => (a.valid_r b).lot ⊤
  have left : 1 - δ/2 < 1 := by linarith
  have right : 1 < 1 + δ/2 := by linarith
  filter_upwards [lot.total.eventually (le_mem_nhds left),
    hl.total.eventually (le_mem_nhds left), hu.total.eventually (ge_mem_nhds right),
    eventually_all.mpr (receipts n)] with i hi lo up paid x hx e
  refine ⟨(1 - δ/2) * a.mass i, rfl, ?_, ?_⟩
  · refine ((le_div_iff₀ (a.mass_pos i)).mp hi).trans_eq (Eq.symm ?_)
    unfold cut Weaver.tuck
    refine ((vox_rank e).weave.weave _ _).trans ?_
    refine Eq.trans (Finset.prod_attach _ (fun b => rk (a.partCut (vox f e) i x b))) ?_
    exact Finset.prod_congr rfl fun b _ =>
      Station.rk_cut _ _ _ _ (vox_rank e) _ (paid b x hx e).1
  · have pay := pays_fold (conv e) _ _ (fun b => l b i) (fun b => u b i) t
      (fun b _ => (paid b x hx e).2)
    rw [show (1 - δ/2) * a.mass i + δ * a.mass i = (1 + δ/2) * a.mass i by ring]
    exact pay.mono (mul_nonneg (by linarith) (a.mass_pos i).le)
      ((le_div_iff₀ (a.mass_pos i)).mp lo) ((div_le_iff₀ (a.mass_pos i)).mp up)

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
