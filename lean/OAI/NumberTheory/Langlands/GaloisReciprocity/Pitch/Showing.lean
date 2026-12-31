module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Title
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Curtain
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Plate

/-!
# The showing conditions imply title laws

Here the basic algebra; sister file for transportation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections OrderDual

variable {R : Arith} (g : Geo) (k : Seat R g.K) (M : MountOp g.S R)

/-- Bundle the conditions for title law proofs. -/
structure Showing (p : Nat.Primes) (w : ℝ) (d : Arc) (F : Profile g.K.G) : Prop
    extends k.Hall p w F, k.Silver M p where
  span : g.C.FiniteSpan
  good : g.K.good p
  watch : Watches g.K p d F
  wide : F.mass < w

variable {g k M} {p : Nat.Primes} {d d' : Arc} {F G : Profile g.K.G} {A : Alphabet}
variable {v w a b : ℝ}

lemma program_sup [Fintype (Rays g p d)] {C : R.Bundle}
    (x : Ray g → C.Cutᵒᵈ) :
    program g k C w p a b d F x =
      Finset.univ.sup fun τ : Rays g p d =>
        k.still C w p a b (x τ) ⊓ k.pane C w p a b F (curtain g k p d τ) := by
  rw [program, dite_eq_left (inferInstance : Finite (Rays g p d))]
  congr
  exact Subsingleton.elim _ _

namespace Showing
variable (h : Showing g k M p w d F)
include h

lemma another (hw : Watches g.K p d' G) (hv : G.mass < v) :
    Showing g k M p v d' G := ⟨h.openAt hv.le,h.toSilver,h.span,h.good,hw,hv⟩

lemma curtain (τ : Ray g) : k.Orbital p (Pitch.curtain g k p d τ) :=
  curtain_orbital h.toValid h.good h.span τ

lemma shutters : k.Shutters p F (fun τ : Rays g p d => Pitch.curtain g k p d τ) :=
  curtains h.toValid h.good h.span h.watch

@[instance_reducible] def rays : Fintype (Rays g p d) :=
  @Fintype.ofFinite _ (rays_finite h.span p d)

variable (a b)

lemma zone_plate (y : g.S.Cut A) :
    k.Zoned (M.r.tile A) w p a b F (k.plate M w p a b F y) :=
  h.zone _ a b ((h.draw _ _ _).split h.wide)

local notation "C" => M.r.tile A
local notation "pl[" τ "]" => k.pane C w p a b F (Pitch.curtain g k p d τ)
local notation "P" => k.plate M w p a b F
local notation "T" => title g k M w p a b d F

lemma title_sup [Fintype (Rays g p d)] (x : Ray g → g.S.Cut A) :
    T x = Finset.univ.sup fun τ : Rays g p d => P (x τ) ⊓ pl[τ] := by
  rw [title, program_sup]
  refine Finset.sup_congr rfl fun τ _ => ?_
  rw [h.plate_eq, inf_right_comm,
    inf_eq_right.mpr (h.pane_le C a b (h.curtain τ)), inf_comm]
  rfl

lemma zone_title (x : Ray g → g.S.Cut A) : k.Zoned C w p a b F (T x) := by
  let := h.rays
  rw [h.title_sup]
  exact Seat.Zoned.finsup
    (fun τ : Rays g p d => h.inf (h.zone_plate a b (x τ)) (h.zone_pane C a b (h.curtain τ))) _

/-- The key clipping identity: on the curtain for τ, the title and
the static plate for τ agree. -/
lemma clip (x : Ray g → g.S.Cut A) (τ : Ray g) :
    T x ⊓ pl[τ] = P (x τ) ⊓ pl[τ] := by
  by_cases ht : TrueAt p d τ
  · let := h.rays
    rw [h.title_sup]
    exact h.clip_piece h.shutters (fun _ => inf_le_right) ⟨τ, ht⟩
  · have e : pl[τ] = ⊥ :=
      h.pane_empty C a b (h.curtain τ) fun _ =>
        .of_forall fun _ _ hv => ht (Visits.trueAt hv)
    rw [e, inf_bot_eq, inf_bot_eq]

variable {a b}

lemma agree {x : Ray g → g.S.Cut A} {y : k.Acut C w p a b}
    (hy : k.Zoned C w p a b F y)
    (e : ∀ τ : Ray g, P (x τ) ⊓ pl[τ] = y ⊓ pl[τ]) : T x = y := by
  let := h.rays
  exact h.clip_ext h.shutters (h.zone_title a b x) hy fun τ => (h.clip a b x τ).trans (e τ)

variable (a b)

lemma constant (x : g.S.Cut A) : T (fun _ => x) = P x :=
  h.agree (h.zone_plate a b x) (fun _ => rfl)

lemma title_bot (A) : title g k M w p a b d F (A := A) ⊥ = ⊥ :=
  (h.constant a b (⊥ : g.S.Cut A)).trans (h.plate_bot ..)

lemma title_top (A) :
    title g k M w p a b d F (A := A) ⊤ = k.aper (M.r.tile A) w p a b F :=
  (h.constant a b (⊤ : g.S.Cut A)).trans (h.plate_top ..)

lemma title_meet (x y : Ray g → g.S.Cut A) : T (x ⊓ y) = T x ⊓ T y := by
  refine h.agree (h.inf (h.zone_title a b x) (h.zone_title a b y)) (fun τ => ?_)
  change P (x τ ⊓ y τ) ⊓ pl[τ] = _
  rw [h.plate_inf]
  have e := congrArg₂ (· ⊓ ·) (h.clip a b x τ) (h.clip a b y τ)
  rw [inf_inf_inf_comm, inf_inf_inf_comm (P (x τ)), inf_idem] at e
  exact e.symm

lemma title_join (x y : Ray g → g.S.Cut A) : T (x ⊔ y) = T x ⊔ T y := by
  refine h.agree ((h.zone_title a b x).sup (h.zone_title a b y)) (fun τ => ?_)
  change P (x τ ⊔ y τ) ⊓ pl[τ] = _
  rw [h.plate_sup, h.zone_sup (h.zone_plate a b _) (h.zone_plate a b _) (h.curtain τ),
    h.zone_sup (h.zone_title a b x) (h.zone_title a b y) (h.curtain τ), h.clip,h.clip]

lemma up_anchor (le : d ≤ d') (x : Ray g → g.S.Cut A) :
    T x = title g k M w p a b d' F x := by
  have h' := h.another (h.watch.up le) h.wide
  refine h.agree (h'.zone_title a b x) (fun τ => ?_)
  have i := h.pane_mono C a b (h.curtain τ) (h'.curtain τ) (fun _ =>
    .of_forall fun _ _ hz => curtain_up g k p le τ _ hz)
  rw [← inf_eq_right.mpr i, ← inf_assoc, ← h'.clip, inf_assoc]

lemma pitch_anchor (i) (x : Ray g → g.S.Cut A) :
    title g k M w p a b (pitched p d i) F (x ∘ rebase i) = T x := by
  have h' := h.another (h.watch.pitch i) h.wide
  refine h'.agree (h.zone_title a b x) (fun τ => ?_)
  rw [curtain_pitch, h.clip, Function.comp_apply]

lemma nest_aperture (hg : Watches g.K p d G) (hw : G.mass < w)
    (n : k.Nests C p a b G F) (x : Ray g → g.S.Cut A) :
    T x ⊓ k.aper C w p a b G = title g k M w p a b d G x := by
  have h' := h.another hg hw
  symm
  have za := ((h.nest_zone n hw.le).mp (h'.zone_aper C a b)).1
  refine h'.agree ((h.nest_zone n hw.le).mpr
    ⟨h.inf (h.zone_title a b x) za, inf_le_right⟩) (fun τ => ?_)
  have i := h.nest_pane n hw.le (h.curtain τ)
  have l := h'.pane_le C a b (h.curtain τ)
  rw [inf_assoc (T x), inf_eq_right.mpr l]
  conv_rhs => rw [← inf_eq_right.mpr i, ← inf_assoc, h.clip, inf_assoc, inf_eq_right.mpr i]
  rw [h.plate_eq, h.plate_eq]
  conv_lhs => rw [inf_right_comm, inf_eq_right.mpr l]
  rw [inf_right_comm (k.aper C w p a b F),
    inf_eq_right.mpr (i.trans (h.pane_le C a b (h.curtain τ)))]

lemma rad_title {q} (hv : F.mass < v) (r : k.Shuttle C q v w p F)
    (x : Ray g → g.S.Cut A) :
    k.radWin C q v w p a b (T x) = title g k M v p a b d F x := by
  have h' := h.another h.watch hv
  have f := r.fast a b
  have z := h.zone_title a b x
  refine (h'.agree ((h.rad_zone r z.1).mpr z) (fun τ => ?_)).symm
  rw [← h.rad_pane r (h.curtain τ)]
  have rp : k.radWin C q v w p a b (P (x τ)) =
      k.plate M v p a b F (x τ) :=
    r.sp_read a b (h.draw _ _ _) hv
  rw [← rp, ← f.inf (h.zone_plate a b _).1 (h.pane_le C a b (h.curtain τ)),
    ← f.inf z.1 (h.pane_le C a b (h.curtain τ)), h.clip]

variable {a b} {a' b' : ℝ}

lemma slide_title (ha : a' ≤ a) (hb : b' ≤ b) (x : Ray g → g.S.Cut A) :
    k.slide C w p a b a' b' (T x) =
      title g k M w p a' b' d F x ⊓ k.slide C w p a b a' b' ⊤ := by
  have z := h.zone_title a b x
  have z' := h.zone_title a' b' x
  let := h.rays
  refine h.clip_ext h.shutters (h.slide_zone ha hb z) ?_ (fun τ => ?_)
  · have t := h.inf z' (h.slide_zone ha hb (h.zone_aper C a b))
    rw [h.slide_aper C ha hb, ← inf_assoc, inf_eq_left.mpr z'.1] at t
    exact t
  · have sp : k.slide C w p a b a' b' (P (x τ)) =
        k.plate M w p a' b' F (x τ) ⊓ k.slide C w p a b a' b' ⊤ :=
      h.stop.slide_sp _ _ ha hb _
    conv_rhs => rw [inf_right_comm, h.clip, inf_right_comm]
    rw [h.clip_slide ha hb z (h.curtain τ), h.clip,
      ← h.clip_slide ha hb (h.zone_plate a b _) (h.curtain τ), sp]

lemma translate_pane
    (φ : k.Acut C w p a b ≃o k.Acut C w p a' b')
    (sp : ∀ y, φ (k.sp C w p a b y) = k.sp C w p a' b' y)
    (el : ∀ (e : k.P.Eval p) y, e.elength (φ y) = e.elength y)
    {N} (hn : k.Orbital p N) :
    φ (k.pane C w p a b F N) = k.pane C w p a' b' F N := by
  apply (k.P.place p).eq_of_eeq
  intro e
  refine Arith.Place.Eval.eeq.trans ?_ (h.pane_spec C _ _ hn e).symm
  rw [Seat.aper, ← sp]
  simp only [Arith.Place.Eval.eeq, Arith.Place.Eval.ele, ← φ.map_inf, el]
  exact h.pane_spec C _ _ hn e

lemma translate_title
    (φ : k.Acut C w p a b ≃o k.Acut C w p a' b')
    (sp : ∀ y, φ (k.sp C w p a b y) = k.sp C w p a' b' y)
    (el : ∀ (e : k.P.Eval p) y, e.elength (φ y) = e.elength y)
    (x : Ray g → g.S.Cut A) :
    φ (T x) = title g k M w p a' b' d F x := by
  let := h.rays
  rw [h.title_sup, map_finset_sup, h.title_sup]
  refine Finset.sup_congr rfl fun τ _ => ?_
  rw [Function.comp_apply, φ.map_inf, h.translate_pane φ sp el (h.curtain τ),
    Seat.plate, Seat.plate, sp]

theorem titleLaw : TitleLaw g k M p w d F where
  bot := h.title_bot
  top := h.title_top
  inf a b := h.title_meet a b
  sup a b := h.title_join a b
  up le a b := h.up_anchor a b le
  pitch i a b := h.pitch_anchor a b i
  nest hg hw _ _ _ n := h.nest_aperture _ _ hg hw n
  rad hv a b := h.rad_title a b hv
  slide ha hb := h.slide_title ha hb
  translate := h.translate_title
  zoned a b := h.zone_title a b

end Showing
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
