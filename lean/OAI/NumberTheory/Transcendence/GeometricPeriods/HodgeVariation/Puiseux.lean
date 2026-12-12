module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.GenericGroup
import all OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLoci
import all OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticHodgeLoci
import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-!
# Generic MT from analyticity

As in IteratedPeriods.HodgeLoci and PeriodSystems.MarkedHodgeLoci.
Here use a local hypothesis directly instead of a chart product, and
we don't assume any a priori geometric generic point property.
Reuse the prior countability, maximality/projection and
analytic continuation. Use also the pointwise test in Sounding.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.GeometricPeriods.Swell

open Groups Matrix Filter Set Topology OAI.NumberTheory.Transcendence.IteratedPeriods

variable {n : Type} [DecidableEq n] [Fintype n]
variable {T : Type}

public lemma reach (N : MHS n) : ∃ b, Reach N b := by
  have f : {i | N.piece i ≠ ⊥}.Finite := N.opposed.finite_piece
  exact ⟨f.toFinset.sup (fun i => i.1.natAbs),
    fun i h => Finset.le_sup (f := fun i : ℤ × ℤ => i.1.natAbs) (f.mem_toFinset.mpr h)⟩

public lemma ballast (N : MHS n) : Ballast (aug N) := by
  refine ⟨matInr n Unit ℂ, matSnd n Unit ℂ, fun σ _ => map_matInr σ.toRingHom,
    fun σ _ => map_matSnd σ.toRingHom, matSnd_mul_matInr, fun z => ?_⟩
  rw [aug, MHS.sum_action, glSum_val, ← msq_matInr, msq_matSnd, MHS.step_action,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl,rfl⟩

def act (M : T → MHS n) : T → HodgeAction n := fun t => (M t).action

lemma act_aug (M : T → MHS n) : act (aug ∘ M) = withTateAction ∘ act M := by
  funext t z
  change ((M t).sum _).action z = glSum ((M t).action z, _)
  rw [MHS.sum_action]
  congr 2
  ext ⟨⟩ ⟨⟩
  rw [MHS.step_action, ← gl1_val]
  simp [hodgeChar_apply, mul_comm]

section

variable [Sounding] (M : T → MHS n)

lemma vector (t : T) (b : Ballast (M t)) :
    RSys.VectorChevalley (mumfordTateGroupOfAction (act M t)) := by
  obtain ⟨k,r⟩ := reach (M t)
  obtain ⟨_,_,e,h⟩ := Sounding.fixed n k
  obtain ⟨v,vn,c,-⟩ := (h _ r).2.2.2 b
  refine ⟨e,_, isRationalPoint_vecMap v, ?_,c⟩
  exact fun z => vn (funext fun i => (algebraMap ℚ ℂ).injective
    ((congrFun z i).trans (map_zero _).symm))

lemma solve (t : T) (out : Outside (aug ∘ M) t) : (M t).mt = group M := by
  change AvoidsProperHodgeLoci (act (aug ∘ M)) t at out
  rw [act_aug] at out
  refine mumfordTateGroup_eq_generic_of_isHodgeGeneric (τ := act M) out ?_
  have h := vector (aug ∘ M) t (ballast _)
  rw [act_aug] at h
  exact h

lemma solve_of_ballast (t : T) (b : Ballast (M t)) (out : Outside M t) :
    (M t).mt = group M :=
  le_antisymm (fiber_le M t)
    (iSup_le (mumfordTateGroup_le_of_vectorStabilizer (τ := act M) out (vector M t b)))

end

lemma pull_loci {M : T → MHS n} {S} (m : S ∈ loci M) {U : Type} (q : U → T) :
    q ⁻¹' S ∈ loci (M ∘ q) := by
  obtain ⟨e,v,rfl⟩ := m
  exact ⟨e,v,rfl⟩

public lemma breezy [Sounding] [TopologicalSpace T] [PreconnectedSpace T]
    {M : T → MHS n} (h : Charts CutsAt M) : Breeze M := by
  let L := loci M ∪ loci (aug ∘ M)
  have cnt : L.Countable := Countable.union
    (countable_hodgeLoci (act M)) (countable_hodgeLoci (act (aug ∘ M)))
  have closed (S) (m : S ∈ L) : IsClosed S ∧ ((interior S).Nonempty → S = univ) := by
    have a (t : T) : (t ∉ S → Sᶜ ∈ 𝓝 t) ∧
        (t ∈ closure (interior S) → t ∈ interior S) := by
      obtain ⟨B,_,q,x,rfl,nq,cq,g⟩ := h t
      obtain ⟨I,_,f,an,e⟩ := g (q ⁻¹' S) (m.imp (fun m => pull_loci m q)
        (fun m => pull_loci (M := aug ∘ M) m q))
      refine ⟨fun nt => ?_,OAI.Analysis.mem_interior_of_local_analytic_equation q nq.symm cq an e⟩
      rw [← nq, mem_map]
      have nz := e.self_of_nhds.not.mp nt
      filter_upwards [e, an.continuousAt.eventually_ne nz] with y ey ny
      exact ey.not.mpr ny
    have cl : IsClopen (interior S) := by
      have e : closure (interior S) = interior S :=
        le_antisymm (fun {t} => (a t).2) subset_closure
      exact ⟨e ▸ isClosed_closure,isOpen_interior⟩
    exact ⟨⟨isOpen_iff_mem_nhds.mpr (fun t => (a t).1)⟩, fun ne =>
      eq_univ_of_univ_subset ((cl.eq_univ ne).symm.subset.trans interior_subset)⟩
  refine ⟨cnt,closed,?_,solve M,
    fun t => solve_of_ballast (aug ∘ M) t (ballast _), solve_of_ballast M⟩
  have := cnt.to_subtype
  have : ∀ᶠ t in residual T, ∀ S : L, t ∈ S.val → ∀ s, s ∈ S.val := by
    apply eventually_countable_forall.mpr
    rintro ⟨S,m⟩
    rcases (interior S).eq_empty_or_nonempty with e | ne
    · have d : Dense Sᶜ := by
        intro t
        rw [closure_compl, e]
        simp
      filter_upwards [residual_of_dense_open (closed S m).1.isOpen_compl d]
        with t nt using fun p => (nt p).elim
    · obtain rfl := (closed S m).2 ne
      exact .of_forall fun _ _ _ => trivial
  exact this.mono fun _ ht => ⟨fun S m => ht ⟨S, .inl m⟩,fun S m => ht ⟨S, .inr m⟩⟩

end OAI.NumberTheory.Transcendence.GeometricPeriods.Swell
