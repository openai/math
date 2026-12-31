module

public import OAI.NumberTheory.Langlands.Law.Step
public import OAI.NumberTheory.Langlands.Law.Mix

/-!
# Descent in a step and the mixing theorem

A diagram descends with prescribed external law if tests against strict
families of coefficients can be computed by putting these coefficients
into the law. We also prove the characterization by uniformity in
bounded coefficients as in P4.

See `Realizable.descends` for existence under the no-ladders bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open Filter
open scoped Topology

variable [Serre.Available.{0}] {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  [TensorMeasured A] {I : Type} {U : UFrame I}

local notation "R" => U.ranked (fun _ => A)

/-- A prescribed external law that predicts ranks against new coefficients. -/
def Descends (L : TLaw C A) (F : AF C (Step U A)) : Prop :=
  ∀ {n : ℕ} (p : Fmt C (Fin n)) (x : Raw R (Fin n)),
    Tendsto (fun i => L ⟨n,p,x.val i⟩) U.f
      (𝓝 ((p.map F).value x.top))

variable {L : TLaw C A} {F : AF C (Step U A)}

theorem Descends.observe (h : Descends L F) :
    observe F (U.rankedDiag A) = L :=
  funext fun t => tendsto_nhds_unique (h t.left (.const U t.right)) tendsto_const_nhds

theorem Descends.realizable (h : Descends L F) : Realizable L :=
  h.observe ▸ step_realizable F

omit [Serre.Available] [TensorMeasured A] in
theorem Fmt.value_iso {ι : Type} [Fintype ι] {p p' q q' : Fmt A ι}
    (e : p.Iso p') (d : q.Iso q') :
    p.value q = p'.value q' :=
  (len A).respectsSplit.sq _ _ (Fmt.pair_iso (tensorBi A) e d)

theorem Descends.eq {G} (h : Descends L F) (k : Descends L G) :
    own F = own G := by
  funext t
  obtain ⟨x,⟨e⟩⟩ := Raw.exists_iso t.right
  change (t.left.map F).value t.right = (t.left.map G).value t.right
  rw [Fmt.value_iso (.refl _) e,Fmt.value_iso (p := t.left.map G) (.refl _) e]
  exact tendsto_nhds_unique (h t.left x) (k t.left x)

theorem Descends.of_own {G} (h : Descends L F) (e : own G = own F) :
    Descends L G := by
  intro n p x
  rw [show (p.map G).value x.top = (p.map F).value x.top from congrFun e ⟨_,p,x.top⟩]
  exact h ..

theorem Descends.pull {D : Ac.{0}} (h : Descends L F) (H : AF D C) :
    Descends (L.pull H) (H.seq F) :=
  fun p => h (p.map H)


variable {ι : Type} [Fintype ι]

omit [Tensor A] [TensorMeasured A] [Fintype ι] in
theorem Raw.bound_size (x : Raw R ι) :
    ∃ m, ∀ᶠ i in U.f, (x.val i).size ≤ m := by
  have t := U.ranked_transfers (fun _ => A)
  exact ⟨_,((t x.src).add (t x.tgt)).eventually (ge_mem_nhds (lt_add_one _))⟩

/-- Uniform prediction for a lifted format. -/
def Raw.Predicts (x : Raw R ι) (f : Fmt A ι → ℝ) : Prop :=
  ∀ m, ∀ ε > 0, ∀ᶠ i in U.f, ∀ q : Fmt A ι, q.size ≤ m → |(x.val i).value q - f q| ≤ ε

theorem Raw.predicts_iff (x : Raw R ι) (f : Fmt A ι → ℝ) :
    x.Predicts f ↔ ∀ y : Raw R ι,
      Tendsto (fun i => f (y.val i)) U.f (𝓝 (x.top.value y.top)) := by
  constructor
  · intro h y
    obtain ⟨m,b⟩ := y.bound_size
    have t : Tendsto (fun i => (x.val i).value (y.val i) - f (y.val i)) U.f (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hp
      filter_upwards [b,h m (ε/2) (half_pos hp)] with i hi h
      rw [Real.dist_eq, sub_zero]
      exact (h _ hi).trans_lt (half_lt_self hp)
    have s : Tendsto (fun i => (x.val i).value (y.val i)) U.f (𝓝 (x.top.value y.top)) :=
      x.rk_pair y
    simpa using s.sub t
  · intro h m ε hp
    let Good i q := |(x.val i).value q - f q| ≤ ε
    have hex (i) : ∃ q : Fmt A ι, q.size ≤ max m (x.val i).size ∧
        (Good i q → ∀ b : Fmt A ι, b.size ≤ m → Good i b) := by
      by_cases he : ∃ b : Fmt A ι, b.size ≤ m ∧ ¬Good i b
      · obtain ⟨b,hb,n⟩ := he
        exact ⟨b,hb.trans (le_max_left ..),fun k => (n k).elim⟩
      · exact ⟨_,le_max_right ..,fun _ b hb => by_contra fun n => he ⟨b,hb,n⟩⟩
    choose q b g using hex
    obtain ⟨r,d⟩ := x.bound_size
    have v : ∀ᶠ i in U.f, (q i).size ≤ max m r :=
      d.mono fun i h => (b i).trans (max_le_max le_rfl h)
    let y : Raw R ι := .of_seq q
      ⟨_,v.mono fun i => le_trans (le_add_of_nonneg_right ((len A).nonneg _))⟩
      ⟨_,v.mono fun i => le_trans (le_add_of_nonneg_left ((len A).nonneg _))⟩
    have s : Tendsto (fun i => (x.val i).value (q i)) U.f (𝓝 (x.top.value y.top)) :=
      x.rk_pair y
    have t := s.sub (h y)
    rw [sub_self] at t
    filter_upwards [Metric.tendsto_nhds.mp t ε hp] with i hi
    rw [Real.dist_eq, sub_zero] at hi
    exact g i hi.le


theorem Descends.uniform (h : Descends L F) {n} (p : Fmt C (Fin n))
    (x : Raw R (Fin n)) (e : (p.map F).Iso x.top) :
    x.Predicts fun q => L ⟨_,p,q⟩ := by
  rw [Raw.predicts_iff]
  intro y
  rw [← Fmt.value_iso e (.refl y.top)]
  exact h p y

theorem descends_of_uniform (h : ∀ {n} (p : Fmt C (Fin n)),
    ∃ x : Raw R (Fin n), Nonempty ((p.map F).Iso x.top) ∧
      x.Predicts fun q => L ⟨_,p,q⟩) :
    Descends L F := by
  intro n p y
  obtain ⟨x,⟨e⟩,u⟩ := h p
  rw [Raw.predicts_iff] at u
  rw [Fmt.value_iso e (.refl _)]
  exact u y

theorem Descends.reindex {J : Type} {V : UFrame J} (h : Descends L F)
    (r : V.Reindex U) :
    Descends L (F.seq (r.ranked _)) := by
  apply descends_of_uniform
  intro n p
  obtain ⟨x,⟨e⟩⟩ := Raw.exists_iso (p.map F)
  refine ⟨x.reindex r,⟨?_⟩,fun m ε hp => r.tendsto.eventually (h.uniform p x e m ε hp)⟩
  rw [Raw.reindex_top]
  exact e.map (r.ranked fun _ => A)


theorem Mixed.descends (h : Mixed L) :
    ∃ (I : Type) (U : UFrame I) (F : AF C (Step U A)),
      U.CI ∧ Descends L F ∧ ∃ N : Net U C A, Nonempty ((BiChart.ofAF F).Iso N.top) := by
  obtain ⟨I,U,P,ci,v,b⟩ := h.uniform
  have et (k) : L.target k = L.sample.target k := by cases k <;> rfl
  obtain ⟨N,hN,rfl⟩ := net_of_tendsto (L := L.sample) (j := AF.id A)
    P (fun k => (et k) ▸ v k)
  obtain ⟨F,-,-,⟨e⟩⟩ := N.top.diagram hN
  refine ⟨I,U,F,ci,descends_of_uniform ?_,N,⟨e⟩⟩
  intro n p
  exact ⟨N.fmt p,⟨e.fmt p⟩,fun m => b ⟨_,p,m⟩⟩

theorem Realizable.descends [AllLengths A] [QLinear A] [LadderAPI]
    (h : Realizable L) (hs : HasSeed A) :
    ∃ (I : Type) (U : UFrame I) (F : AF C (Step U A)), U.CI ∧ Descends L F := by
  obtain ⟨I,U,F,ci,d,-⟩ := (h.mixed hs).descends
  exact ⟨I,U,F,ci,d⟩

end OAI.NumberTheory.Langlands.Law

