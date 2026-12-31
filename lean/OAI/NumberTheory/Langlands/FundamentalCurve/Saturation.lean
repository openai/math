module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatSat.Reserve

/-!
# Saturation under matrix readings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatSat

open Shadow Shadow.Stage

universe u

variable {k W M : Type u} [CommRing k] {P : Pool W} {m : M → Model k P} {B : Stage m}

namespace Reserve

variable (L : Reserve B)

/-- A reservation is free at this state: its matrix units commute. -/
def Free (q : Key B) (A : B.State) : Prop :=
  ∀ z, ∀ x ∈ A.alg, Commute (L.unit q z) x

/-- The matrix test has a scalar solution in the state, with controlled support. -/
def Solved (q : Key B) (A : B.State) : Prop :=
  ∃ y : Ix q.n → Families m,
    (∀ i, y i ∈ A.alg) ∧ solves (fun s => (q.t s).val) y ∧
    ∀ S : Set P.I, L.row q ∈ S → (∀ s, (q.t s).val ∈ B.envOn S) →
      ∀ i, y i ∈ B.envOn S

/-- Our invariant: every reservation is either free or solved.
We take a maximal state with this property. -/
def Ready (A : B.State) : Prop :=
  ∀ q, L.Free q A ∨ L.Solved q A

theorem mem_env q z : L.unit q z ∈ B.env :=
  B.envOn_mono (Set.subset_univ _) (L.support q z)

theorem commute {q r} (h : q ≠ r) (z w) : Commute (L.unit q z) (L.unit r w) :=
  envOn_disjoint_commute (by simpa using L.inj.ne h) (L.support _ _) (L.support _ _)

variable {L} {q : Key B} {A A' : B.State}

theorem Solved.mono (h : L.Solved q A) (le : A ≤ A') : L.Solved q A' := by
  obtain ⟨y, hy, hs⟩ := h
  exact ⟨y, fun i => le (hy i), hs⟩

theorem free_span {g} (hg : B.Joint g)
    (h : ∀ z, ∀ x ∈ g, Commute (L.unit q z) x) : L.Free q hg.span := by
  have le : hg.span.alg ≤ Subalgebra.centralizer k (Set.range (L.unit q)) := by
    apply Algebra.adjoin_le
    intro x hx
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨z,rfl⟩
    exact hx.elim (fun hx => (chart_env_commute hx (L.mem_env q z)).symm) (h z x)
  exact fun z x hx => (Subalgebra.mem_centralizer_iff k).mp (le hx) _ ⟨z,rfl⟩

variable (L)

theorem ready_base (A : B.State) : L.Ready (A.move L.base) := by
  intro q
  refine .inl (free_span (A.joint.move L.base) ?_)
  rintro z _ ⟨x,hx,rfl⟩
  exact envOn_disjoint_commute (by simpa using L.fresh q) (L.support q z)
    (rowAct_mem_envOn_range _ (A.safe hx))

theorem exists_max (A : B.State) :
    ∃ A', A.Places L.base A' ∧ Maximal L.Ready A' := by
  suffices ∃ A', A.move L.base ≤ A' ∧ Maximal L.Ready A' by
    obtain ⟨A', h, m⟩ := this
    exact ⟨A', fun _ hx => h (A.places_move _ hx), m⟩
  refine zorn_le_nonempty₀ {A | L.Ready A} ?_ _ (L.ready_base A)
  intro c hc ch _ _
  let g := {x | ∃ a ∈ c, x ∈ a.alg}
  have hg : B.Joint g := by
    constructor
    · rintro _ ⟨a,_,ha⟩
      exact a.safe ha
    · rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
      rcases ch.total ha hb with h | h
      · exact b.commute (h hx) hy
      · exact a.commute hx (h hy)
  have le : ∀ a ∈ c, a ≤ hg.span :=
    fun a ha _ hx => hg.subset_span ⟨a,ha,hx⟩
  refine ⟨_, fun q => ?_, le⟩
  apply or_iff_not_imp_right.mpr
  intro hn
  apply free_span
  rintro z x ⟨a,ha,hx⟩
  rcases hc ha q with h|h
  · exact h z x hx
  · exact (hn (h.mono (le a ha))).elim

variable {L} {R : Type u} [CommRing R] {n : ℕ}

/-- Reading at a maximal ready state. If not solved, it is free to read in the
reserved row. Adding this solution keeps readiness: this test becomes solved,
and all other free rows are disjoint. Hence by maximality it is already solved. -/
theorem maximal_solves (h : Maximal L.Ready A) (j : ℕ)
    (f : R →+* Families m) (hf : ∀ r, f r ∈ A.alg) {t : Slot n → R} (ht : Valid t) :
    L.Solved ⟨j,n,fun s => ⟨f (t s), A.safe (hf _)⟩⟩ A := by
  let q : Key B := ⟨j,n,fun s => ⟨f (t s), A.safe (hf _)⟩⟩
  change L.Solved q A
  rcases h.1 q with free|done
  swap; exact done
  let u : Mat n k →+* Families m := L.unit q
  let y := scan f u ∘ mats t
  have hs : solves (f ∘ t) y := scan_solves _ _ (fun z _ => free z _ (hf _)) ht
  have supp (S : Set P.I) (r : L.row q ∈ S) (hs : ∀ s, f (t s) ∈ B.envOn S) (i) :
      y i ∈ B.envOn S :=
    scan_mem f u (X := mats t i) (S := (B.envOn S).toSubring)
      (fun _ _ => hs _) fun z =>
      B.envOn_mono (Set.singleton_subset_iff.mpr r) (L.support q z)
  have joint : B.Joint ((A.alg : Set _) ∪ Set.range y) := by
    apply A.joint.union
    · constructor
      · rintro _ ⟨i,rfl⟩
        exact supp Set.univ trivial (fun _ => A.safe (hf _)) i
      · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
        exact hs.commute i j
    · rintro x _ hx ⟨i,rfl⟩
      exact scan_commute f u (fun _ _ => A.commute hx (hf _)) (fun z => (free z _ hx).symm)
  have le : A ≤ joint.span := fun _ hx => joint.subset_span (.inl hx)
  have solved : L.Solved q joint.span :=
    ⟨y, fun i => joint.subset_span (.inr ⟨i,rfl⟩), hs, supp⟩
  have ready : L.Ready joint.span := by
    intro r
    by_cases eq : r = q
    · exact .inr (eq.symm ▸ solved)
    rcases h.1 r with fr | sr
    · left
      apply free_span
      rintro z x (hx | ⟨i,rfl⟩)
      · exact fr z _ hx
      · exact scan_commute f u (fun _ _ => fr z _ (hf _)) (L.commute eq z)
    · exact .inr (sr.mono le)
  exact solved.mono (h.2 ready le)

theorem maximal_closed (h : Maximal L.Ready A) : Closed A.R := by
  intro n t ht
  obtain ⟨y,hy,hs,_⟩ := maximal_solves h 0 A.values.toRingHom (fun x => x.2) ht
  exact ⟨fun i => ⟨y i, hy i⟩,
    solves.of_injective (f := A.values.toRingHom) hs A.values_injective⟩

theorem maximal_part (h : Maximal L.Ready A) (S : Set P.I) (j : ℕ)
    (hj : Set.range (L.col j) ⊆ S) : Closed (A.part S) := by
  intro n t ht
  let f := (A.values.comp (A.part S).val).toRingHom
  obtain ⟨y,hy,hs,supp⟩ := maximal_solves h j f (fun x => x.val.2) ht
  refine ⟨fun i => ⟨⟨y i, hy i⟩, ?_⟩,
    solves.of_injective (f := f) hs (A.values_injective.comp Subtype.val_injective)⟩
  refine supp S (hj ?_) (fun s => (t s).2) i
  exact L.mem ⟨j,n,fun s => ⟨f (t s), A.safe (t s).val.2⟩⟩

end Reserve
end OAI.NumberTheory.Langlands.FundamentalCurve.MatSat

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

universe u

variable {k W M : Type u} [CommRing k] {P : Pool W} {m : M → Model k P} (B : Stage m)

/-- The matrix saturation theorem. -/
theorem closedTheorem : B.ClosedTheorem := by
  intro room A
  obtain ⟨L⟩ := MatSat.Reserve.nonempty room
  obtain ⟨A', h, h'⟩ := L.exists_max A
  exact ⟨L.base, A', L.col, h, L.disjoint,
    (MatSat.Reserve.maximal_closed h').fppfClosed,
    fun S j hj => (MatSat.Reserve.maximal_part h' S j hj).fppfClosed⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
