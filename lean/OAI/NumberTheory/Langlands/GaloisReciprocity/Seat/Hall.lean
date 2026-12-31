module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Pane algebra

Consequences of the raw lens laws and pane law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky}

structure Hall (S : Seat R K) (p : Nat.Primes) (w : ℝ) (F : Profile K.G) : Prop
    extends S.Laws, S.PaneLaw where
  hp : p ∈ S.m.retained
  broad : F.mass ≤ w

variable {S : Seat R K} {p : Nat.Primes} {w : ℝ} {F G : Profile K.G} {M N : S.Mask p}

theorem mass_compl {s : Set K.Z} (F : Profile K.G) (hs : MeasurableSet s) :
    (F.restrict hs).mass + (F.restrict hs.compl).mass = F.mass := by
  rw [← Profile.mass_add]
  congr 1
  ext z
  by_cases h : z ∈ s <;> simp [h]

theorem ApertureLaw.off_mask (s : S.ApertureLaw) (hp : p ∈ S.m.retained)
    (hw : F.mass ≤ w) (hm : S.Orbital p M) (C a b) (e : S.P.Eval p) :
    e.elength (S.aper C w p a b (F.restrict (hm.measurable e)) ⊓
      S.aper C w p a b (F.restrict (hm.measurable e).compl)) ≤ 0 := by
  refine (s.upper C hp ?_ ((mass_compl F (hm.measurable e)).le.trans hw) a b e).trans ?_
  · exact .of_forall fun z => by by_cases h : z ∈ M e <;> simp [h]
  · have : ∀ j, S.contact p j e (F.restrict (hm.measurable e))
        (F.restrict (hm.measurable e).compl) = 0 := by
      intro j
      apply contact_zero
      exact .of_forall fun z => by by_cases h : z ∈ M e <;> simp [h,hm.hop_iff]
    simp [this]

namespace Hall

variable (h : S.Hall p w F)

include h

theorem nonneg : 0 ≤ w := F.mass_nonneg.trans h.broad

theorem stop : S.Station p := h.station h.hp

theorem openAt {v} (hv : G.mass ≤ v) : S.Hall p v G := { h with broad := hv }

theorem narrow (hg : G.toFun ≤ᵐ[K.κ] F) : S.Hall p w G :=
  h.openAt ((mass_le hg).trans h.broad)

variable (C : R.Bundle) (a b : ℝ)

theorem rk_aper :
    rk (S.aper C w p a b F) = Arith.width a b * (F.mass * C.rank) := by
  rw [aper, h.stop.rk_sp, h.rk_slot' h.broad]

theorem zone {x} (hx : S.Split C F w x) : S.Zoned C w p a b F (S.sp C w p a b x) :=
  h.zoned C h.hp h.broad a b hx

theorem zone_aper : S.Zoned C w p a b F (S.aper C w p a b F) :=
  h.zone _ _ _ (h.split_slot h.nonneg F)

theorem pane_spec (hm : S.Orbital p M) (e : S.P.Eval p) :
    e.eeq (S.pane C w p a b F M)
      (S.aper C w p a b (F.restrict (hm.measurable e))) :=
  h.spec C h.hp hm h.broad a b e _

theorem aper_mono {G G' : Profile K.G} (le : G.toFun ≤ᵐ[K.κ] G') :
    S.aper C w p a b G ≤ S.aper C w p a b G' :=
  h.stop.sp_mono _ _ _ _ (h.slot_mono C h.nonneg le)

theorem pane_le (hm : S.Orbital p M) :
    S.pane C w p a b F M ≤ S.aper C w p a b F :=
  (S.P.place p).le_of_ele fun e => (h.pane_spec C a b hm e).1.trans
    (e.ele_of_le (h.aper_mono C a b (restrict_le ..)))

theorem pane_mono (hm : S.Orbital p M) (hn : S.Orbital p N)
    (le : ∀ e, ∀ᵐ z ∂K.κ, F z ≠ 0 → z ∈ M e → z ∈ N e) :
    S.pane C w p a b F M ≤ S.pane C w p a b F N := by
  refine (S.P.place p).le_of_ele fun e => (h.pane_spec C a b hm e).1.trans
    ((e.ele_of_le (h.aper_mono C a b ?_)).trans (h.pane_spec C a b hn e).2)
  filter_upwards [le e] with z hz
  by_cases hz₁ : z ∈ M e
  · by_cases hz₂ : z ∈ N e
    · simp [hz₁,hz₂]
    · have : F z = 0 := by_contradiction fun he => hz₂ (hz he hz₁)
      simp [hz₁,hz₂,this]
  · by_cases hz₂ : z ∈ N e <;> simp [hz₁,hz₂]

theorem pane_widen (hm : S.Orbital p M) (le : G.toFun ≤ᵐ[K.κ] F) :
    S.pane C w p a b G M ≤ S.pane C w p a b F M := by
  refine (S.P.place p).le_of_ele fun e => ((h.narrow le).pane_spec C a b hm e).1.trans
    ((e.ele_of_le (h.aper_mono C a b ?_)).trans (h.pane_spec C a b hm e).2)
  filter_upwards [le] with z hz
  by_cases hm : z ∈ M e <;> simp [hm,hz]

theorem pane_disjoint (hm : S.Orbital p M) :
    Disjoint (S.pane C w p a b F M) (S.pane C w p a b F (fun e => (M e)ᶜ)) := by
  rw [disjoint_iff]
  refine (S.P.place p).eq_of_eeq fun e => ?_
  apply Arith.Place.Eval.eeq.symm
  apply (e.ele_of_le bot_le).antisymm
  rw [e.elength_bot,
    ((h.pane_spec C a b hm e).inf (h.pane_spec C a b hm.compl e)).length]
  exact h.off_mask h.hp h.broad hm C a b e

theorem pane_cover (hm : S.Orbital p M) :
    S.pane C w p a b F M ⊔ S.pane C w p a b F (fun e => (M e)ᶜ) =
      S.aper C w p a b F := by
  simpa only [inf_eq_right.mpr (h.pane_le C a b hm),
      inf_eq_right.mpr (h.pane_le C a b hm.compl)] using
    (h.zone_aper C a b).2 M hm

theorem pane_pair (hm : S.Orbital p M) {C a b}
    (g : S.Hall p w G)
    (hm' : ∀ M, S.Orbital p M → S.pane C w p a b G M ≤ S.pane C w p a b F M) :
    S.aper C w p a b G ⊓ S.pane C w p a b F M = S.pane C w p a b G M := by
  rw [← g.pane_cover C a b hm]
  exact Halves.left (h.pane_disjoint C a b hm) (hm' _ hm) (hm' _ hm.compl)

theorem pane_restrict (hm : S.Orbital p M) (le : G.toFun ≤ᵐ[K.κ] F) :
    S.aper C w p a b G ⊓ S.pane C w p a b F M = S.pane C w p a b G M :=
  h.pane_pair hm (h.narrow le) (fun _ hm => h.pane_widen C a b hm le)

theorem pane_inter (hm : S.Orbital p M) (hn : S.Orbital p N) :
    S.pane C w p a b F M ⊓ S.pane C w p a b F N =
      S.pane C w p a b F (fun e => M e ∩ N e) := by
  refine (S.P.place p).eq_of_eeq fun e =>
    ((h.pane_spec C a b hm e).inf (e.eeq_refl _)).trans ?_
  have le := restrict_le F (hm.measurable e)
  rw [h.pane_restrict C a b hn le]
  refine ((h.narrow le).pane_spec C a b hn e).trans ?_
  refine Arith.Place.Eval.eeq.trans ?_ (h.pane_spec C a b (hm.inter hn) e).symm
  suffices ((F.restrict (hm.measurable e)).restrict (hn.measurable e)) =
      F.restrict ((hm.measurable e).inter (hn.measurable e)) by rw [this]; exact e.eeq_refl _
  ext z
  by_cases hm : z ∈ M e <;> by_cases hn : z ∈ N e <;> simp [hm,hn]

theorem zone_pane (hm : S.Orbital p M) :
    S.Zoned C w p a b F (S.pane C w p a b F M) := by
  refine ⟨h.pane_le C a b hm, fun N hn => ?_⟩
  apply (S.P.place p).eq_of_eeq
  intro e
  have he := h.pane_spec C a b hm e
  refine ((he.inf (e.eeq_refl _)).sup (he.inf (e.eeq_refl _))).trans ?_
  have le := restrict_le F (hm.measurable e)
  rw [h.pane_restrict C a b hn le, h.pane_restrict C a b hn.compl le,
    (h.narrow le).pane_cover C a b hn]
  exact he.symm

theorem pane_full (hm : S.Orbital p M)
    (full : ∀ e, ∀ᵐ z ∂K.κ, F z ≠ 0 → z ∈ M e) :
    S.pane C w p a b F M = S.aper C w p a b F := by
  refine (h.pane_le C a b hm).antisymm ((S.P.place p).le_of_ele fun e =>
    (e.ele_of_le (h.aper_mono C a b ?_)).trans (h.pane_spec C a b hm e).2)
  filter_upwards [full e] with z hz
  by_cases h : z ∈ M e
  · simp [h]
  · have : F z = 0 := by_contradiction fun he => h (hz he)
    simp [h,this]

theorem pane_empty (hm : S.Orbital p M)
    (empty : ∀ e, ∀ᵐ z ∂K.κ, F z ≠ 0 → z ∉ M e) :
    S.pane C w p a b F M = ⊥ := by
  have d := h.pane_disjoint C a b hm
  rw [h.pane_full C a b hm.compl empty, disjoint_iff,
    inf_eq_left.mpr (h.pane_le C a b hm)] at d
  exact d

end Hall

variable {C : R.Bundle} {a b : ℝ} {x y : S.Acut C w p a b}

theorem Zoned.halves (hx : S.Zoned C w p a b F x) (hm : S.Orbital p M) :
    Halves x (S.pane C w p a b F M) (S.pane C w p a b F (fun e => (M e)ᶜ)) :=
  hx.2 M hm

theorem Zoned.bot : S.Zoned C w p a b F ⊥ :=
  ⟨bot_le, fun _ _ => by simp⟩

theorem Zoned.sup (hx : S.Zoned C w p a b F x) (hy : S.Zoned C w p a b F y) :
    S.Zoned C w p a b F (x ⊔ y) :=
  ⟨sup_le hx.1 hy.1, fun _ hm => (hx.halves hm).sup (hy.halves hm)⟩

namespace Hall
variable (h : S.Hall p w F)
include h

theorem inf (hx : S.Zoned C w p a b F x) (hy : S.Zoned C w p a b F y) :
    S.Zoned C w p a b F (x ⊓ y) :=
  ⟨inf_le_left.trans hx.1, fun _ hm =>
    (hx.halves hm).inf (hy.halves hm) (h.pane_disjoint C a b hm)⟩

theorem zone_sup (hx : S.Zoned C w p a b F x) (hy : S.Zoned C w p a b F y)
    (hm : S.Orbital p M) :
    (x ⊔ y) ⊓ S.pane C w p a b F M =
      x ⊓ S.pane C w p a b F M ⊔ y ⊓ S.pane C w p a b F M :=
  (hx.halves hm).cut_sup (hy.halves hm) (h.pane_disjoint C a b hm)

open scoped RankMetric
omit h in
theorem closed_zone (S : Seat R K) (C w p a b F) :
    IsClosed {x | S.Zoned C w p a b F x} := by
  unfold Zoned
  simp_rw [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_id continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_id.inf continuous_const).sup
        (continuous_id.inf continuous_const)) continuous_id)

end Hall

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
