module

public import OAI.NumberTheory.Langlands.GlobalAssembly.BookComparison
public import OAI.NumberTheory.Langlands.GlobalAssembly.Morph
public import OAI.NumberTheory.Langlands.GlobalComparison

/-!
# Candidate comparison (P2)
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open CFT WeilAtlas

variable {F E : GObj} {K L : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Group L] [TopologicalSpace L] [GalCompact L] {X : ClassFamily K} {Y : ClassFamily L}

open GW

variable (C : WeilCandidate K)

open Classical in
@[expose] def book : Book K where
  cl {M} _ _ i := if _ : IsGalois ℚ M then C.cl i else 1
  wants {F} _ := IsGalois ℚ F
  high f := (galois_iff _).mp f.gal

theorem book_cl {M : Type} [Field M] [NumberField M] [g : IsGalois ℚ M]
    (i : ClosureHom ℚ M) : (book C).cl i = C.cl i := by
  unfold book
  exact dite_eq_left g

variable {C}

theorem book_norm (h : C.Criterion) : (book C).Norm := by
  intro F E i j wi wj a x
  change IsGalois ℚ F at wi
  change IsGalois ℚ E at wj
  rw [book_cl,book_cl,h.cl_map]

theorem book_good {x} (h : C.Good x) :
    (book C).ledger.Good (ledger family) x := by
  obtain ⟨w,g,e⟩ := h
  refine ⟨w,g,?_⟩
  intro F i wi n hx
  change IsGalois ℚ F at wi
  obtain ⟨y,hy⟩ := (over_iff ..).mp hx
  obtain ⟨z,hz⟩ := (over_iff i (w^n)).mp (by
    change TimeGroup.gal _ _ ∈ i.range
    rw [map_pow,g,← map_pow]
    exact hx)
  rw [← hy,← hz,(book C).mark,book_cl,mark]
  exact e _ _ n _ hy _ hz

theorem book_plenty (h : C.Criterion) :
    (book C).ledger.Plenty (ledger family) := by
  intro F i wi H op e x hx
  change IsGalois ℚ F at wi
  obtain ⟨y,rfl⟩ := (over_iff ..).mp hx
  let G := H.comap (inc K i).toMonoidHom
  have closed : IsClosed (G : Set (ZF K i.toClosureHom)) :=
    (H.isClosed_of_isOpen op).preimage (inc K i).continuous
  change y ∈ G
  refine closure_minimal ?_ closed (h.generates i.toClosureHom y)
  apply Subgroup.closure_le (K := G) |>.mpr
  exact fun z hz => e _ ((over_iff ..).mpr ⟨z,rfl⟩) (book_good hz)

theorem book_matches (h : C.Criterion) :
    (book C).ledger.Matches (ledger family) := by
  intro F f g
  obtain ⟨σ,eσ⟩ := f.onto g
  obtain ⟨_,o, x,hx,rfl⟩ := h.dense_gal.inter_open_nonempty _
    (f.op.preimage (continuous_id.div' (continuous_const (y := σ))))
    ⟨σ,show σ/σ ∈ f.range by rw [div_self']; exact f.range.one_mem⟩
  obtain ⟨w,gw,p⟩ := book_good hx
  have e : (book C).ledger.proj f x = g := by
    have := (f.one_iff (TimeGroup.gal K x / σ)).mpr o
    rw [map_div,eσ] at this
    exact div_eq_one.mp this
  refine ⟨x,w,e,(congrArg f.q gw).trans e,p _ ((book C).high f) _ ?_⟩
  rw [← (book C).ledger.one_iff,map_pow,e,pow_orderOf_eq_one]

theorem comparison [GlobalFormation] [GlobalWeilLaws] : WeilComparison where
  conjugate := by
    intro D _ f g hg hc
    obtain ⟨w,gw,h⟩ := conjugate GlobalWeilLaws.model.toIsWeilBase g f
      (fun x => (hg x).symm) (by
        intro F i
        have gal := (galois_iff _).mp i.gal
        exact ⟨F,i,le_rfl,fun x y z hy hz => (hc _ _ x _ _ hz hy).symm⟩)
    exact ⟨w,gw,fun x => by rw [← h,div_eq_mul_inv]⟩
  lift C h := by
    obtain ⟨p,e⟩ := compare (book_norm h) (book_matches h) (.inr (book_plenty h))
      GlobalWeilLaws.model.toIsWeilBase
    refine ⟨p,?_⟩
    intro F _ _ gal i
    rw [← book_cl C]
    ext x
    rw [MotionHom.pullWeil_apply]
    exact e (arrow i) gal x
  onto p h := (promote GlobalWeilLaws.model.toIsWeilBase p (by
    intro F f c
    have gal := (galois_iff _).mp f.gal
    obtain ⟨x,hx⟩ := h _ f.toClosureHom c
    rw [MotionHom.pullWeil_apply] at hx
    exact ⟨x,hx⟩)).2

end OAI.NumberTheory.Langlands.GlobalAssembly
