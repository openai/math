module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Hall

/-!
# Nested panes

We can resize an aperture (via shuttle or time window changes)
or nest it in a larger one under `Nests`. These operations preserve
the pane decompositions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Seat R K} {p q : Nat.Primes}
variable {C : R.Bundle} {v w a b : ℝ} {F G : Profile K.G} {M : S.Mask p}
variable {x : S.Acut C w p a b}

namespace Hall

variable (h : S.Hall p w G)
include h

theorem rad_pane (r : S.Shuttle C q v w p G) (hm : S.Orbital p M) (a b) :
    S.radWin C q v w p a b (S.pane C w p a b G M) = S.pane C v p a b G M := by
  refine (S.P.place p).eq_of_eeq fun e =>
    ((r.fast a b).eeq (h.pane_spec C a b hm e)).trans ?_
  rw [(r.mono (restrict_le ..)).carry]
  exact ((h.openAt r.broad).pane_spec C a b hm e).symm

theorem nest_pane (n : S.Nests C p a b F G) (hf : F.mass ≤ w) (hm : S.Orbital p M) :
    S.pane C w p a b F M ≤ S.pane C w p a b G M := by
  obtain ⟨u,hu,hw,ne⟩ := ((eventually_ge_atTop (F ⊔ G).mass).and
    ((eventually_ge_atTop w).and n)).exists
  have k := h.openAt hu
  have lf : F.toFun ≤ᵐ[K.κ] (F ⊔ G : Profile K.G) := .of_forall fun _ => le_sup_left
  have lg : G.toFun ≤ᵐ[K.κ] (F ⊔ G : Profile K.G) := .of_forall fun _ => le_sup_right
  obtain ⟨q,hq,l,r⟩ := (h.frequently_retained.and_eventually
    ((h.cof_shuttle C h.hp F).and (h.cof_shuttle C h.hp G))).exists
  rw [← (k.narrow lf).rad_pane (l hq hf hw) hm, ← (k.narrow lg).rad_pane (r hq h.broad hw) hm]
  refine (S.ferry_radWin ..).mono ?_
  rw [← k.pane_restrict C a b hm lf, ← k.pane_restrict C a b hm lg]
  exact inf_le_inf ne le_rfl

theorem nest_inf (n : S.Nests C p a b F G) (hf : F.mass ≤ w) (hm : S.Orbital p M) :
    S.aper C w p a b F ⊓ S.pane C w p a b G M = S.pane C w p a b F M :=
  h.pane_pair hm (h.openAt hf) (fun _ => h.nest_pane n hf)

theorem nest_zone (n : S.Nests C p a b F G) (hf : F.mass ≤ w) :
    S.Zoned C w p a b F x ↔ S.Zoned C w p a b G x ∧ x ≤ S.aper C w p a b F := by
  constructor
  · intro hx
    exact ⟨⟨hx.1.trans (h.of_nests h.hp n hf h.broad), fun _ hm =>
      (hx.halves hm).mono (h.nest_pane n hf hm) (h.nest_pane n hf hm.compl)⟩, hx.1⟩
  · rintro ⟨hx, le⟩
    refine ⟨le, fun _ hm => ?_⟩
    rw [← h.nest_inf n hf hm, ← h.nest_inf n hf hm.compl,
      ← inf_assoc, inf_eq_left.mpr le, ← inf_assoc, inf_eq_left.mpr le]
    exact hx.2 _ hm

theorem widen_zone (lf : F.toFun ≤ᵐ[K.κ] G) :
    S.Zoned C w p a b F x ↔ S.Zoned C w p a b G x ∧ x ≤ S.aper C w p a b F :=
  h.nest_zone (h.nests_mono C h.hp lf) (h.narrow lf).broad

theorem rad_zone (r : S.Shuttle C q v w p G) (le : x ≤ S.aper C w p a b G) :
    S.Zoned C v p a b G (S.radWin C q v w p a b x) ↔ S.Zoned C w p a b G x := by
  have f := r.fast a b
  unfold Zoned
  rw [and_iff_right le, and_iff_right ((f.mono le).trans_eq (r.carry a b))]
  refine forall_congr' fun M => forall_congr' fun hm => ?_
  rw [← h.rad_pane r hm, ← h.rad_pane r hm.compl, ← f.inf le (h.pane_le C a b hm),
    ← f.inf le (h.pane_le C a b hm.compl), ← f.sup]
  exact ⟨f.inj ((sup_le inf_le_left inf_le_left).trans le) le, congrArg _⟩

variable {a' b' : ℝ}

theorem slide_aper (C) (ha : a' ≤ a) (hb : b' ≤ b) :
    S.slide C w p a b a' b' (S.aper C w p a b G) =
      S.aper C w p a' b' G ⊓ S.slide C w p a b a' b' ⊤ :=
  h.stop.slide_sp C w ha hb _

theorem slide_pane (C) (ha : a' ≤ a) (hb : b' ≤ b) (hm : S.Orbital p M) :
    S.slide C w p a b a' b' (S.pane C w p a b G M) =
      S.pane C w p a' b' G M ⊓ S.slide C w p a b a' b' ⊤ := by
  refine (S.P.place p).eq_of_eeq fun e =>
    ((S.ferry_slide ..).eeq (h.pane_spec C a b hm e)).trans ?_
  rw [aper, h.stop.slide_sp C w ha hb]
  exact (h.pane_spec C _ _ hm e).symm.inf (e.eeq_refl _)

theorem slice_pane (C) (ha : a ≤ b') (hb : b' ≤ b) (hm : S.Orbital p M) :
    S.slide C w p a b a b' (S.pane C w p a b G M) = S.pane C w p a b' G M := by
  rw [h.slide_pane C le_rfl hb hm, ← h.stop.sp_top C w a b,
    h.stop.slice_sp C w ha hb, h.stop.sp_top, inf_top_eq]

theorem slide_zone (ha : a' ≤ a) (hb : b' ≤ b) (hx : S.Zoned C w p a b G x) :
    S.Zoned C w p a' b' G (S.slide C w p a b a' b' x) := by
  have f := S.ferry_slide C w p a b a' b'
  refine ⟨(f.mono hx.1).trans ((h.slide_aper C ha hb).trans_le inf_le_left), fun M hm => ?_⟩
  rw [← hx.2 M hm, f.sup]
  exact Halves.of_pieces
    ((f.mono inf_le_right).trans ((h.slide_pane C ha hb hm).trans_le inf_le_left))
    ((f.mono inf_le_right).trans ((h.slide_pane C ha hb hm.compl).trans_le inf_le_left))

theorem clip_slide (ha : a' ≤ a) (hb : b' ≤ b) (hx : S.Zoned C w p a b G x)
    (hm : S.Orbital p M) :
    S.slide C w p a b a' b' x ⊓ S.pane C w p a' b' G M =
      S.slide C w p a b a' b' (x ⊓ S.pane C w p a b G M) := by
  have f := S.ferry_slide C w p a b a' b'
  conv_lhs => rw [← hx.2 M hm, f.sup]
  exact Halves.left (h.pane_disjoint C _ _ hm)
    ((f.mono inf_le_right).trans ((h.slide_pane C ha hb hm).trans_le inf_le_left))
    ((f.mono inf_le_right).trans ((h.slide_pane C ha hb hm.compl).trans_le inf_le_left))

theorem slide_clip (ha : a' ≤ a) (hm : S.Orbital p M) (x) :
    S.slide C w p a b a' b (x ⊓ S.pane C w p a b G M) =
      S.slide C w p a b a' b x ⊓ S.pane C w p a' b G M := by
  have f := S.fast_slide C w p ha b ⊤
  rw [f.inf le_top le_top, h.slide_pane C ha le_rfl hm, ← inf_assoc,
    inf_eq_left.mpr (inf_le_left.trans (f.mono le_top))]

theorem zone_long (ha : a' ≤ a) :
    S.Zoned C w p a' b G (S.slide C w p a b a' b x) ↔ S.Zoned C w p a b G x := by
  refine ⟨fun hx => ?_, h.slide_zone ha le_rfl⟩
  have f := S.fast_slide C w p ha b ⊤
  constructor
  · refine (f.le_iff le_top le_top).mp ?_
    rw [h.slide_aper C ha le_rfl]
    exact le_inf hx.1 (f.mono le_top)
  · intro M hm
    refine f.inj le_top le_top ?_
    rw [f.sup, h.slide_clip ha hm, h.slide_clip ha hm.compl]
    exact hx.2 M hm

end Hall
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
