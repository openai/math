module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Approval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PositionDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Orders
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tone
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Carry

/-!
# Positioning markings and candidate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

open CategoryTheory

variable {k l : Type} [Field k] [Field l] (e : Retag k l)
  {R S T : CommAlgCat.{0} k}


open Display Recovery TopologicalSpace
open scoped CompactlySupported

variable {D : Display l} [IsSite D]

theorem simple (h : SimpleSite D) : SimpleSite (e.site D) := by
  have he : e.symm.site (e.site D) = D := by
    change (e.symm.trans e).site D = D
    rw [symm_trans]; rfl
  exact Ambient.simpleView (e.symm.visit (e.site D)) (he.symm ▸ h)

local notation "v" => e.visit D

variable {X : Type} [TopologicalSpace X] (M : Marks X D)

def marks : Marks X (e.site D) where
  ord b := (M.ord b).view v

omit [IsSite D] in
theorem marks_law (h : M.Law) : (e.marks M).Law where
  zero := congrArg (·.view v) h.zero
  anti _ _ l := Eqn.view_mono _ (h.anti l)
  add _ _ := congrArg (·.view v) (h.add _ _)
  envelope := h.envelope
  sandwich T := h.sandwich ((e.visit D).obj T)
  patch b := congrArg (·.view v) (h.patch b)


theorem view_pos (s a) :
    (M.pos s a).view v = (e.marks M).pos s a := Frac.view_frac ..

theorem view_m0 (s) :
    (M.m0 s).view v = (e.marks M).m0 s := e.view_pos M s _

theorem marks_fracs (h : M.Fracs) : (e.marks M).Fracs where
  toLaw := e.marks_law _ h.toLaw
  inv hp := by
    erw [← view_m0,← view_pos,Frac.view_isInvertible]
    exact h.inv hp

theorem marks_signed (s f I) :
    M.Signed s f I ↔ (e.marks M).Signed s f (I.view v) := by
  have inj : Function.Injective (Frac.view (U := M.patch s) v) := (Frac.viewIso v).injective
  constructor
  · rintro ⟨c,a,b,x,y,d,r⟩
    refine ⟨?_,a,b,x,y,d,?_⟩
    · erw [← view_m0, ← Frac.view_mul, c]
    · erw [← view_pos, ← view_pos, ← Frac.view_mul, r]
  · rintro ⟨c,a,b,x,y,d,r⟩
    refine ⟨inj ?_,a,b,x,y,d,inj ?_⟩
    · rw [Frac.view_mul,view_m0]; exact c
    · rw [Frac.view_mul,view_pos,view_pos]; exact r


theorem frac_surj (s) (I : Frac ((e.marks M).patch s)) :
    ∃ J : Frac (M.patch s), J.view v = I := (Frac.viewIso (U := M.patch s) v).surjective I

theorem marks_frac (h : M.Fracs) (s f) :
    (M.frac s f).view v = (e.marks M).frac s f := by
  unfold Marks.frac
  split
  next hx =>
    exact ((e.marks_fracs M h).frac_unique ((e.marks_signed M ..).mp hx.choose_spec)).symm
  next hx =>
    split
    next hy =>
      obtain ⟨I,hI⟩ := hy
      obtain ⟨J,rfl⟩ := e.frac_surj M s I
      exact (hx ⟨J,(e.marks_signed M ..).mpr hI⟩).elim
    · exact e.view_one

theorem locallyGenerated {U : D.Patch} (I : Frac U) (h : I.LocallyGenerated) :
    (I.view v).LocallyGenerated := by
  intro T
  refine ((e.visit D).comapLocally (h _)).mono ?_
  intro Y _ hY
  refine ⟨le_rfl, fun f x hx => ?_⟩
  exact (e.visit D).comapLocally (hY.generated.gen ((e.visit D).map f) hx)

theorem marks_classifies (h : M.Classifies) : (e.marks M).Classifies where
  toFracs := e.marks_fracs _ h.toFracs
  ord_le_iff := (Eqn.view_le_iff v).trans h.ord_le_iff
  largest {s I} he := by
    obtain ⟨I,rfl⟩ := (Eqn.view_bijective v).surjective I
    exact Eqn.view_mono _ (h.largest ((Patch.view_le_iff v).mp he))
  reflects s I J he := by
    obtain ⟨I,rfl⟩ := (Eqn.view_bijective v).surjective I
    obtain ⟨J,rfl⟩ := (Eqn.view_bijective v).surjective J
    refine Eqn.view_mono _ (h.reflects s ((Frac.view_le_iff v).mp ?_))
    rw [Frac.view_frac,Frac.view_frac]
    exact he
  generated {s I} he := by
    obtain ⟨I,rfl⟩ := e.frac_surj M s I
    erw [← view_m0,Frac.view_isInvertible] at he
    exact e.locallyGenerated I (h.generated he)
  classify {s I} he := by
    obtain ⟨I,rfl⟩ := e.frac_surj M s I
    erw [← view_m0,Frac.view_isInvertible] at he
    obtain ⟨f,sup,rfl⟩ := h.classify he
    exact ⟨f,sup,(e.marks_frac M h.toFracs ..).symm⟩

section
variable {G : Ground} [ContinuousConstSMul G.Z G.Pt]
    {S : Deck D G.Z} {M : Marks G.Pt D}

theorem marks_spectrum (h : M.Spectrum S.move) :
    (e.marks M).Spectrum (e.deck S).move where
  turn a z := congrArg (·.view v) (h.turn a z)
  patches := (Patch.view_le_iff v).trans h.patches
  patch_bot := congrArg (·.view v) h.patch_bot
  union s T := h.union s ((e.visit D).obj T)
  upper {s U} le := by
    obtain ⟨U,rfl⟩ := (Patch.view_bijective v).surjective U
    obtain ⟨t,rfl⟩ := h.upper (s := s) ((Patch.view_le_iff v).mp le)
    exact ⟨t,rfl⟩
  invariant {U} ne inv := by
    obtain ⟨U,rfl⟩ := (Patch.view_bijective v).surjective U
    obtain ⟨x,hx⟩ := h.invariant (U := U)
      (fun eq => ne (congrArg (·.view v) eq))
      (fun z => (Patch.view_bijective v).injective (inv z))
    exact ⟨x,Patch.view_mono _ hx⟩

theorem candidate (h : Candidate S M) : Candidate (e.deck S) (e.marks M) :=
  ⟨e.simple h.simple, e.marks_classifies _ h.marks.toClassifies, e.marks_spectrum h.marks.spectrum⟩

end

open HeckeLFunctions Forms

theorem marks_orders (h : M.Fracs) : (e.marks M).orders = e.orders M.orders :=
  congrArg (fun idl => { (e.marks M).orders with ideal := idl })
    (funext fun _ => funext fun _ => (e.marks_frac M h ..).symm)

variable [HaveComponent k] [HaveComponent l]

theorem positioned_setup {P} (L : Orders D P) (m : Markings D) :
    (e.orders L).setup (e.markings m).approvals = e.setup (L.setup m.approvals) :=
  congrArg (Lift.Setup.mk (e.orders L))
    (e.marking_family m (δ := L.denominators) (δ' := (e.orders L).denominators)
      False (e.orders_denom L))

theorem positioned_notes {G : Ground} {M : Marks G.Pt D} (h : M.Fracs) (o : G.Retained) :
    notes (e.marks M) o = e.setup (notes M o) := by
  unfold notes
  rw [e.marks_orders M h]
  exact e.positioned_setup M.orders (ink M o)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
