module

public import OAI.NumberTheory.Langlands.Hyper.Internal
public import OAI.NumberTheory.Langlands.Hyper.Color

/-!
# Top filtration on diagonal hypercohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {V W : Coeff k C}

namespace Internal

/-- Coefficient degree doesn't exceed internal grade. -/
def Upper (a : Internal V) : Prop :=
  ∀ ⦃X i n x⦄, (a.gr X).Homog i x → (V.dg X).Homog n x → i < n → x = 0

namespace Upper

variable {a : Internal V} (h : a.Upper)

include h in
lemma d_last {X i x} (hx : (a.gr X).Homog i x) (hc : (V.dg X).Homog i x) : (V.dg X).d x = 0 :=
  h ((a.d X).pres hx) ((V.dg X).degree_d.homog hc) (by omega)

include h in
/-- Last term: brutal truncation ≥ i of internal grade i. -/
abbrev last (i : ℤ) : Subcomplex V where
  s X := (a.gr X).piece i ⊓ (V.dg X).piece i
  res u _ hx := ⟨(a.res u).pres hx.1,(V.degree_res u).pres hx.2⟩
  scale X t _ hx := ⟨(a.spin X t).pres hx.1, ((V.dg X).degree_scale t).pres hx.2⟩
  d _ _ hx := by rw [h.d_last hx.1 hx.2]; exact Submodule.zero_mem _

variable [CharZero k]

lemma pure_last (X i x) : ((h.last i).coeff.dg X).Homog i x :=
  fun t => Subtype.ext (x.prop.2 t)

lemma zero_last (X i x) : ((h.last i).coeff.dg X).d x = 0 :=
  Subtype.ext (h.d_last x.prop.1 x.prop.2)

omit [CharZero k] in
lemma of_high {X i n x} (hx : (a.gr X).Homog i x) (hc : (V.dg X).Homog n x)
    (hi : i ≤ n) : x ∈ (h.last i).s X := by
  rcases hi.eq_or_lt with rfl|hi
  · exact ⟨hx,hc⟩
  · rw [h hx hc hi]; exact Submodule.zero_mem _

def lastPiece (i) :=
  (a.piece i).lift (h.last i).incl fun _ x => x.prop.1

lemma post_lastPiece (i) (x : AbsH J (h.last i).coeff) :
    H.post (a.piece i).incl (H.post (h.lastPiece i) x) = H.post (h.last i).incl x := by
  rw [H.post_post]; rfl

/-- Top filtration, regarded as a subspace of full H via `injective_incl`. -/
def top (J : GrothendieckTopology C) (i : ℤ) : Submodule k (AbsH J V) :=
  ((H.gr J _ (h.last i).coeff).piece i).map (H.post (h.last i).incl)

variable {i : ℤ} {x : AbsH J V}

lemma top_diag (hx : x ∈ h.top J i) :
    a.Diag x ∧ (H.gr J _ _).Homog i x := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact diag_piece_iff.mpr ⟨_,(H.degree_post _).pres hy,h.post_lastPiece i y⟩

lemma top_piece_iff (y : AbsH J (a.piece i).coeff) :
    H.post (a.piece i).incl y ∈ h.top J i ↔
      ∃ z, (H.gr J _ _).Homog i z ∧ H.post (h.lastPiece i) z = y := by
  constructor
  · rintro ⟨z,hz,e⟩; exact ⟨z,hz,a.injective_incl i ((h.post_lastPiece i z).trans e)⟩
  · rintro ⟨z,hz,rfl⟩; exact ⟨z,hz,(h.post_lastPiece i z).symm⟩

variable {B G : Type} [AddCommGroup B] [Module k B] [AddCommGroup G] [Module k G]
  {m : G →ₗ[k] B} {d : Chart (h.last i).coeff i B}
  (s : d.Settled J m)

/-- Top classes from parameters. -/
def param : G →ₗ[k] AbsH J V :=
  H.post (h.last i).incl ∘ₗ s.cls

lemma top_param : x ∈ h.top J i ↔ ∃ g, h.param s g = x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨g,rfl⟩ := s.onto hy
    exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,s.homog_cls g,rfl⟩

lemma param_rep (g) :
    ∃ f : Cycle ((scalars k C).single 0) V i, H.cls J f = h.param s g ∧
      ∀ X, f.app X (.up 1) = (d.val X (m g)).val := by
  refine ⟨((h.last i).incl.comp (s.rep g)).cast (zero_add _), ?_, ?_⟩
  · change _ = H.post _ (H.cls J (s.rep g))
    rw [H.post_cls]
    exact H.roof_cast ..
  · intro X; rw [Cycle.cast_app,Cycle.comp_app,LinearMap.comp_apply,s.rep_app]
    rw [show (ULift.up.{1} (1:k)).down = 1 from rfl, one_smul]
    rfl

variable {b : Internal W} {f : Cycle V W 0}

def map (h' : b.Upper) (hf : a.Pres b f) (i) :=
  (h'.last i).lift (f.pre (h.last i).incl)
    (fun X x => ⟨(hf X).pres x.prop.1, (f.degree X).pres x.prop.2⟩)

lemma post_top (h' : b.Upper) (hf : a.Pres b f) (hx : x ∈ h.top J i) :
    H.post f x ∈ h'.top J i := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨_, (H.degree_post (h.map h' hf i)).pres hy, ?_⟩
  rw [H.post_post,H.post_post]
  rfl

variable {D : Type 1} [SmallCategory D] {F : D ⥤ C} {K : GrothendieckTopology D}

omit [CharZero k] in
include h in
lemma pull (F : D ⥤ C) : (a.pull F).Upper :=
  fun _ _ _ _ hx => h hx

lemma pull_top (p : Lifts F K J) (hx : x ∈ h.top J i) :
    H.pull p x ∈ (h.pull F).top K i := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨_,(H.degree_pull p).pres hy,(H.pull_post p (h.last i).incl y).symm⟩

end Upper
end Internal
end OAI.NumberTheory.Langlands.Hyper
