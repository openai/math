module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Horizontal
public import OAI.NumberTheory.Langlands.Palette.Cadence
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Band
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Round
public import OAI.NumberTheory.Langlands.Harmonic.ModelE
public import OAI.NumberTheory.Langlands.Hyper.Voice

/-!
# Album coefficients on quotients and twisted models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album


open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported


section
variable (A) [G.DivPull] [HaveOmega k]

def band (N : Cutoff) : A.Band where
  V := A.music N
  a P := (A.score N P).internal
  upper P := (A.score N P).upper
  pull j := (act_isMap N j).hom
  pres := act_internal N
  up := (A.act N).up
  comp := (A.act N).comp

end

namespace Dance

variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

variable (N : Cutoff) (E : Twist Γ)

lemma sub_one : r.sub 1 = 𝟙 _ := congrArg (fun t : P ⟶ P => t.sub) (map_one r.φ)
lemma sub_mul (g h) : r.sub (g*h) = r.sub h ≫ r.sub g :=
  congrArg (fun t : P ⟶ P => t.sub) (map_mul r.φ g h)

abbrev base : Round Γ where
  ring := H.B N P.n
  pull g := H.pullB le_rfl (r.sub g)
  one := by rw [sub_one,H.pullB_id]
  mul _ _ := by rw [sub_mul]; exact H.pullB_comp ..

abbrev model : Round Γ where
  ring := H.R P.n
  pull g := H.pullR (r.sub g)
  one := by rw [sub_one,H.pullR_id]
  mul _ _ := by rw [sub_mul]; exact H.pullR_comp ..

/-- Top section parameters. -/
abbrev Bg (i) := (r.base N).piece E i

/-- Twisted model space. -/
abbrev Out (i : ℤ) : Submodule ℂ (H.RE E P.n) := H.invarPiece r.sub E.act i

lemma toR_along : (r.base N).Along r.model id (H.toR N P.n).L where
  pres := (H.toR ..).pres
  eqv _ _ := (H.toR_pull ..).symm

/-- Map presenting the model. -/
def present (i) : r.Bg N E i →L[ℂ] r.Out E i :=
  Round.samePiece E (r.toR_along N) i

lemma present_slice (i x l) :
    leftSlice l (r.present N E i x).val = H.toR N P.n (leftSlice l x.val) :=
  Round.samePiece_slice E (r.toR_along N) i x l

namespace Step

variable {r s E} (b : r.Step s) {F : Twist Δ} {u : F →L[ℂ] E}

lemma sq (g) : r.sub g ≫ b.f.sub = b.f.sub ≫ s.sub (b.i g) :=
  congrArg (fun t : P ⟶ Q => t.sub) (b.eqv g)

lemma along_base :
    (s.base N).Along (r.base N) b.i (H.pullB (le_refl N) b.f.sub).L where
  pres := (H.pullB ..).pres
  eqv g x := by
    let e₁ := H.pullB_comp (le_refl N) b.f.sub le_rfl (r.sub g)
    let e₂ := H.pullB_comp (le_refl N) (s.sub (b.i g)) le_rfl b.f.sub
    rw [← b.sq] at e₂
    exact DFunLike.congr_fun (e₁.symm.trans e₂) x

lemma along_model :
    s.model.Along r.model b.i (H.pullR b.f.sub).L where
  pres := (H.pullR ..).pres
  eqv g x := by
    have e₁ := H.pullR_comp b.f.sub (r.sub g)
    have e₂ := H.pullR_comp (s.sub (b.i g)) b.f.sub
    rw [← b.sq] at e₂
    exact DFunLike.congr_fun (e₁.symm.trans e₂) x

variable {b}

/-- Pullback on base and model. -/
def bg (h : b.Allow u) (i) : s.Bg N F i →L[ℂ] r.Bg N E i :=
  (b.along_base N).mapPiece h i
def out (h : b.Allow u) (i) : s.Out F i →L[ℂ] r.Out E i :=
  b.along_model.mapPiece h i

lemma out_val (h : b.Allow u) (i x) :
    (out h i x).val = H.pullRE b.f.sub u x.val := rfl

lemma bg_slice (h : b.Allow u) (i x l) :
    leftSlice l (bg N h i x).val = H.pullB (le_refl N) b.f.sub (leftSlice (l.comp u) x.val) :=
  (b.along_base N).mapPiece_slice h i x l

lemma out_slice (h : b.Allow u) (i x l) :
    leftSlice l (out h i x).val = H.pullR b.f.sub (leftSlice (l.comp u) x.val) :=
  b.along_model.mapPiece_slice h i x l

lemma present_bg (h : b.Allow u) (i x) :
    r.present N E i (bg N h i x) = out h i (s.present N F i x) := by
  refine Subtype.ext (leftSlice_ext fun l => ?_)
  rw [present_slice,bg_slice,out_slice,present_slice,H.toR_pull]

end Step

variable [G.DivPull] [HaveOmega k]

/-- Coefficients with twist. -/
abbrev W := (A.band N).field r E
/-- Hypercohomology on quotient. -/
abbrev Total := (A.band N).total r E
/-- Top filtration on quotient. -/
abbrev top := (A.band N).top r E

def key : (r.base N).Key ((A.band N).inner_upper r) where
  sec X := ((A.score N P).sections.app (r.up X)).toLinearMap
  res v := act_base N (r.hop v)
  high {X} := Palette.sec_last _ _ (r.up X)
  inj X := Palette.sec_injective _ _ (r.up X)
  lift {X _ x} := Palette.sec_surj _ _ (r.up X) x

def bgCycle (i) (x : r.Bg N E i) :
    Cycle ((scalars _ _).single 0) (r.W N E) i :=
  (r.key N).cycle E i x

lemma bgCycle_app (i x X t l) :
    (r.bgCycle N E i x).app X t l =
      t.down • (A.score N P).sections.app (r.up X) (leftSlice l x.val) := rfl

variable (w : Whole (A.D P).J)

/-- Class of a last-degree section. -/
def bgClass (i) : r.Bg N E i →ₗ[ℂ] r.Total N E :=
  (r.key N).param E i w

lemma bgClass_eq (i x) :
    r.bgClass N E w i x = Hyper.H.cls _ (r.bgCycle N E i x) :=
  (r.key N).param_eq E i w x

include w in
lemma top_bg (i x) : x ∈ r.top N E i ↔ ∃ y, r.bgClass N E w i y = x :=
  (r.key N).top E i w x

lemma voice_bg (i x) :
    Voice (r.bgClass N E w i x) i (fun X => (r.key N).secE E X x.val) :=
  ⟨_,(r.bgClass_eq ..).symm,fun _ => one_smul ℂ _⟩

lemma transport_bg {F : Twist Δ} {u : F →L[ℂ] E} {b : r.Step s} (h : b.Allow u)
    (v : Whole (A.D Q).J) (i x) :
    (A.band N).transport h (s.bgClass N F v i x) =
      r.bgClass N E w i (Step.bg N h i x) := by
  refine ((s.voice_bg ..).transport b.F.lifts ((A.band N).arrow h)).eq (r.voice_bg ..)
    (fun X => LinearMap.ext fun l => ?_)
  change (A.act N).map (b.along X)
    ((A.score N Q).sections.app _ (leftSlice (l.comp u) x.val)) =
    (A.score N P).sections.app _ (leftSlice l _)
  erw [Step.bg_slice]
  exact act_base ..

/-- Slice of restriction to the power, into ring hypercohomology. -/
def hear (l : E →L[ℂ] ℂ) : r.Total N E →ₗ[ℂ] RingH (A.D P).J (A.music N P) :=
  RingH.ofH.toLinearMap ∘ₗ (A.band N).slice r E l

lemma hear_bg (i x l) :
    r.hear N E l (r.bgClass N E w i x) =
      (A.score N P).base (A.D P).J (leftSlice l x.val) := by
  have t := (r.voice_bg N E w i x).transport r.incl.lifts ((A.band N).eval r E l)
  have h : RingH.Rep (r.hear N E l (r.bgClass N E w i x)) i
      (fun X => (A.score N P).sections.app X (leftSlice l x.val)) := t
  erw [Palette.base_eq]
  exact h.eq ((A.score N P).sections.rep _ ((r.base N).homog_slice E x l)) (fun _ => rfl)

/-- Literal restriction, with coefficients still twisted (trivialized via slices). -/
def res := Hyper.H.pull (V := r.W N E) (L := scalars _ _) r.incl.lifts

abbrev upstairsTop :=
  (((A.band N).high r E).pull r.incl.functor).top (A.D P).J

lemma res_eq_iff (x y) :
    r.res N E x = r.res N E y ↔ ∀ l, r.hear N E l x = r.hear N E l y :=
  (A.band N).pull_eq_iff ..

lemma res_top_iff (i x) :
    r.res N E x ∈ r.upstairsTop N E i ↔
      ∀ l, r.hear N E l x ∈ H.top N (A.trial P) (A.D P).J i :=
  ((A.band N).pull_top_iff ..).trans (forall_congr' fun _ =>
    ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨_,h,e⟩ => RingH.ofH.injective e ▸ h⟩)

end Dance
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
