module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiBasis
public import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-! # Semialgebraic descriptions on names

Corroboration for algorithm formats (Paper 1, theorem A, geometric input).

The finite format for Betti bases uses dual cycles. To describe a singular
simplex one gives its graph on scheme frame names, as polynomial sign
conditions on the real coordinates. We show these are precisely the
simplices semialgebraic over real algebraic numbers.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective

open AlgebraicGeometry CategoryTheory Geo

variable {k : Set ℝ} {R : Type} [CommRing R]

namespace PP

variable {ι : Type}

lemma sa_holds (e : Expr R ι) :
    SA k (fun z : (Sp R).pt ℂ × (ι → ℂ) => holds e z.1.toRingHom z.2) := by
  classical
  unfold holds clauseHolds
  simp only [← List.mem_toFinset]
  apply SA.exists_mem_finset
  intro c _
  apply SA.ex
  apply SA.forall_mem_finset
  intro p _
  refine (SA.mv_eval₂ p (SA.pi ?_) (fun _ => ?_)).eq SA.zero
  · rintro (i|j) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> sadef
  · sadef

lemma Definable.sa {p : Pred R ι} (h : Definable p) :
    SA k (fun z : (Sp R).pt ℂ × (ι → ℂ) => p z.1.toRingHom z.2) := by
  obtain ⟨e,he⟩ := h
  exact (sa_holds e).congr' fun _ => he _ _

end PP

namespace AGFrame

variable {X : SchFT R} [AGFrame X]

lemma sa_names_affine {A : Type} [CommRing A] [IsNoetherianRing A] (e : Sp A ⟶ X.X) :
    SA k (fun z : (Sp A).pt ℂ × (Vars X → ℂ) => names z.2 (e.pt z.1)) := by
  let x : X.X.pt A := ⟨e⟩
  refine (definable x).sa.congr' fun z => ?_
  change names z.2 (e.pt (Sp.pt z.1.toRingHom)) ↔ _
  rw [Sp.pt_toRingHom]

variable [IsNoetherianRing R]

private lemma global {ι : Type} [Finite ι] {A : ι → Type} [∀ i, CommRing (A i)]
    (e : ∀ i, Sp (A i) ⟶ X.X) [inst : ∀ i, IsOpenImmersion (e i)]
    (h : ∀ x : X.X, ∃ i, x ∈ Set.range (e i)) :
    SA k (fun z : X.X.pt ℂ × (Vars X → ℂ) => names z.2 z.1) := by
  have ha : SA k (fun z : X.X.pt ℂ × (Vars X → ℂ) =>
      ∃ i, ∃ t : z.1.support ∈ Set.range (e i),
        names z.2 ((e i).pt (z.1.lift (e i) t))) := by
    apply SA.exists_finite
    intro i
    have : IsNoetherianRing (A i) :=
      isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian (e i ≫ X.π))
    apply SA.exists_proof (SA.self.fst.support (e i).opensRange)
    refine (sa_names_affine (e i)).comp
      (f := fun z : {z : X.X.pt ℂ × (Vars X → ℂ) // z.1.support ∈ Set.range (e i)} =>
        (z.val.1.lift (e i) z.property,z.val.2)) ?_
    sadef
  simp only [Scheme.pt.pt_lift] at ha
  refine ha.congr' fun z => ?_
  obtain ⟨i,t⟩ := h z.1.support
  exact ⟨fun ⟨_,_,hz⟩ => hz, fun hz => ⟨i,t,hz⟩⟩

lemma sa_names :
    SA k (fun z : X.X.pt ℂ × (Vars X → ℂ) => names z.2 z.1) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  let c := X.X.affineCover.finiteSubcover
  exact global (inst := show ∀ i, IsOpenImmersion (c.f i) by infer_instance)
    c.f fun x => ⟨_,c.covers x⟩

lemma sa_iff_names {s : (Sp R).pt ℂ} (hs : SA.Const k s)
    {T : Type} [SACoord T] (f : T → X.pt s) :
    SA k f ↔ SA k (fun z : T × (Vars X → ℂ) => names z.2 (f z.1).val) := by
  constructor
  · exact fun h => sa_names.comp ((h.comp SA.self.fst).val.prod_mk SA.self.snd)
  · intro h
    have := SA.an_object X.π hs
    have hg : SA k (fun z : T × X.pt s => ∃ a, names a (f z.1).val ∧ names a z.2.val) :=
      SA.ex ((h.comp (SA.self.fst.fst.prod_mk SA.self.snd)).and
        (sa_names.comp (SA.self.fst.snd.val.prod_mk SA.self.snd)))
    refine SA.graph_iff.mpr (hg.congr' fun ⟨t,x⟩ => ?_)
    dsimp only
    constructor
    · rintro ⟨a,hf,hx⟩
      exact Subtype.ext (AGFrame.unique ((f t).property.trans x.property.symm) hf hx)
    · rintro rfl
      exact (exists_name (f t).val).imp fun _ ha => ⟨ha,ha⟩

end AGFrame

open MvPolynomial

lemma sa_iff_dnf {V : Type} (p : (V → ℝ) → Prop) :
    SA ∅ p ↔ ∃ d : DNF V, ∀ x, d.eval x ↔ p x := by
  have := EffQE.assemblyStep
  constructor
  · intro h
    refine DNF.of_raw (SA.prop_iff.mp h) (fun x => x) ?_ (by simp)
    rintro _ ⟨i,_,rfl,rfl⟩
    exact ⟨i,fun _ => rfl⟩
  · rintro ⟨d,hd⟩
    have := DNF.assemblyStepQE
    refine SA.empty_iff_qf_int.mpr ((d.to_qf _ X).congr fun x => ?_)
    rw [show eval₂Hom (Int.castRingHom ℝ) x ∘ X = x from funext fun _ => by simp]
    exact hd x

lemma sa_iff_dnf_of_coords {T : Type} [SACoord T] [SAObject ∅ T]
    {V : Type} [Finite V] (u : T → V → ℝ) (hu : SA ∅ u) (hi : Function.Injective u)
    (p : T → Prop) :
    SA ∅ p ↔ ∃ d : DNF V, ∀ t, d.eval (u t) ↔ p t := by
  constructor
  · intro hp
    have h : SA ∅ (fun x => ∃ t, p t ∧ u t = x) := by sadef
    obtain ⟨d,hd⟩ := (sa_iff_dnf _).mp h
    refine ⟨d,fun t => ?_⟩
    simp [hd, hi.eq_iff]
  · rintro ⟨d,hd⟩
    have h : SA ∅ d.eval := (sa_iff_dnf _).mpr ⟨d,fun _ => Iff.rfl⟩
    exact (h.comp hu).congr' hd

namespace BasisFormat

open AGFrame Betti

variable {X : SchFT R} [AGFrame X] {q : ℕ}

def realCoords (z : simplex q × (Vars X → ℂ)) : FormulaVar q X → ℝ :=
  coords z.1 z.2

lemma sa_realCoords : SA k (realCoords (X := X) (q := q)) := by
  apply SA.pi
  rintro (i|⟨j,_ | _⟩) <;> simp only [realCoords,coords,Sum.elim_inl,Sum.elim_inr] <;> sadef

lemma inj_realCoords : Function.Injective (realCoords (X := X) (q := q)) :=
  fun _ _ h => Prod.ext
    (Subtype.ext (funext fun i => congrFun h (.inl ⟨i,()⟩)))
    (funext fun j => Complex.ext
      (congrFun h (.inr ⟨j,.inl ()⟩))
      (congrFun h (.inr ⟨j,.inr ()⟩)))

/-- Precisely the semialgebraic simplices, over the real algebraic numbers,
are described by this format. -/
theorem sa_iff_format [IsNoetherianRing R] {s : (Sp R).pt ℂ} (hs : SA.Const ∅ s)
    (σ : C(simplex q, X.pt s)) :
    SA ∅ σ ↔ ∃ p : DNF (FormulaVar q X),
      ∀ t a, p.eval (coords t a) ↔ names a (σ t).val := by
  rw [sa_iff_names hs, sa_iff_dnf_of_coords realCoords sa_realCoords inj_realCoords]
  simp only [Prod.forall, realCoords]

end BasisFormat

end OAI.NumberTheory.Transcendence.Effective
