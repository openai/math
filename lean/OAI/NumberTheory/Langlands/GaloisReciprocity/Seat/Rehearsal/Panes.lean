module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rehearsal.Capture
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Clip
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Realizing all orbital panes

A shadow at a fixed pitch has one aperture capturing it.
At joint width, intersect with that aperture. This tests the shadow!
Descend by a shuttle, and take Boolean combinations via the lattice.
Only the complement case needs a separate observation (the complement
of a shadow is a union of another shadow and a fixed time mask).
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rehearsal

open Langlands

open Langlands.ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Seat R K} {P : S.Peeler} {p : Nat.Primes}
variable {F G : Profile K.G} {M N : S.Mask p}
variable [Arith.EvalRank] (h : S.Rehearsal P p)
variable (C : R.Bundle) (a b w : ℝ)

private def Realized (C : R.Bundle) (a b w : ℝ) (F : Profile K.G) (M : S.Mask p) : Prop :=
  ∃ x, ∀ (e : S.P.Eval p) (he : MeasurableSet (M e)),
    e.eeq x (S.aper C w p a b (F.restrict he))

include h

variable {w} (hw : F.mass ≤ w)
include hw

private lemma cut (hm : S.Orbital p M) (le : G.toFun ≤ᵐ[K.κ] F) (e : S.P.Eval p) :
    e.eeq (S.aper C w p a b G ⊓ S.aper C w p a b (F.restrict (hm.measurable e)))
      (S.aper C w p a b (G.restrict (hm.measurable e))) := by
  have n := F.mass_nonneg.trans hw
  have g := h.split_widen (C:=C) hw le (h.split_slot n G)
  have c := h.station_rehearsal.sp_clip (h.off_mask h.hp hw hm C a b e) (g.halves _)
  rwa [h.recast_mask hw le le_rfl, inf_eq_right.mpr (h.slot_mono C n (restrict_le ..))] at c

variable {C a b}

private lemma inter (hm : S.Orbital p M) (hn : S.Orbital p N)
    (m : Realized C a b w F M) (n : Realized C a b w F N) :
    Realized C a b w F (fun e => M e ∩ N e) := by
  obtain ⟨x,xh⟩ := m
  obtain ⟨y,yh⟩ := n
  refine ⟨x ⊓ y, fun e _ => ((xh e (hm.measurable e)).inf
    (yh e (hn.measurable e))).trans ?_⟩
  have u := h.cut C a b hw hn (restrict_le F (hm.measurable e)) e
  rwa [restrict_restrict] at u

private lemma union (hm : ∀ e, MeasurableSet (M e)) (hn : S.Orbital p N)
    (m : Realized C a b w F M) (n : Realized C a b w F N) :
    Realized C a b w F (fun e => M e ∪ N e) := by
  have u := F.mass_nonneg.trans hw
  have sub (s t : Set K.Z) (hs : MeasurableSet s) (ht : MeasurableSet t) (st : s ⊆ t) :
      S.aper C w p a b (F.restrict hs) ≤ S.aper C w p a b (F.restrict ht) := by
    refine h.aper_mono u (.of_forall fun z => ?_)
    by_cases hz : z ∈ s
    · simp [hz,st hz]
    · by_cases ht : z ∈ t <;> simp [hz,ht]
  obtain ⟨x,xh⟩ := m
  obtain ⟨y,yh⟩ := n
  refine ⟨x ⊔ y, fun e he => ((xh e (hm e)).sup (yh e (hn.measurable e))).trans
    ⟨e.ele_of_le (sup_le (sub _ _ _ _ Set.subset_union_left)
      (sub _ _ _ _ Set.subset_union_right)),?_⟩⟩
  have le := restrict_le F he
  have t := h.station_rehearsal.sp_halves (h.off_mask h.hp hw hn C a b e)
    ((h.split_widen hw le (h.split_slot u _)).halves _)
  have c := h.cut C a b hw hn.compl le e
  rw [restrict_restrict] at c
  exact t.2.trans ((e.ele_of_le (inf_le_right.trans le_sup_right)).sup_le
    (c.1.trans (e.ele_of_le ((sub _ _ _ (hm e) (fun _ hz =>
      Or.resolve_right hz.1 hz.2)).trans le_sup_left))))

variable (C a b)

variable {U : Set K.Z}

private lemma shadowCase (hs : MeasurableSet U) (lo hi : ℝ)
    (hl : hi - lo < logPrime p) (hb : ∀ z ∈ U, z.1.toAdd ∈ Set.Icc lo hi) :
    Realized C a b w F (S.shadow p U) := by
  obtain ⟨G,o,c⟩ := h.capture C a b hs lo hi hl hb F
  have hm : S.Orbital p (S.shadow p U) := .shadow hs lo hi hl hb
  have f : F.toFun ≤ᵐ[K.κ] (F ⊔ G).toFun := .of_forall fun _ => le_sup_left
  have g : G.toFun ≤ᵐ[K.κ] (F ⊔ G).toFun := .of_forall fun _ => le_sup_right
  obtain ⟨W,r,t⟩ := exists_ge_ge w (F ⊔ G).mass
  have u := F.mass_nonneg.trans (hw.trans r)
  obtain ⟨q,hq,k⟩ := (h.frequently_retained.and_eventually (h.cof_shuttle C h.hp F)).exists
  have sh := k hq hw r
  refine ⟨S.radWin C q w W p a b (S.aper C W p a b F ⊓ S.aper C W p a b G), fun e he => ?_⟩
  have v := restrict_le F he
  rw [← (sh.mono v).carry]
  apply Arith.Place.Eval.eeq.pull
  refine ⟨(e.ele_of_le (inf_le_inf le_rfl (h.aper_mono u ?_))).trans
    (h.cut C a b t hm f e).1, (e.ele_of_le (h.aper_mono u v)).le_inf
      (h.of_subframe (c e he) ((mass_le v).trans (hw.trans r)) ((mass_le g).trans t))⟩
  rw [Profile.coe_restrict]
  refine .of_forall fun z => ?_
  by_cases hz : z ∈ S.shadow p U e
  · rw [Set.indicator_of_mem hz]
    exact le_sup_right
  rw [Set.indicator_of_notMem hz]
  exact (o z (fun k => hz ⟨0, by rwa [hop_zero]⟩)).le

private lemma complShadow (hs : MeasurableSet U) (lo hi : ℝ)
    (hl : hi - lo < logPrime p) (hb : ∀ z ∈ U, z.1.toAdd ∈ Set.Icc lo hi) :
    Realized C a b w F (fun e => (S.shadow p U e)ᶜ) := by
  let d (j : ℤ) (z : K.Z) := z.1.toAdd + j * logPrime p
  let band : Set K.Z := {z | z.1.toAdd ∈ Set.Icc lo hi}
  let pitches := ⋃ j, d j ⁻¹' Set.Icc lo hi
  have mb : MeasurableSet band :=
    measurableSet_Icc.preimage continuous_fst.toAdd.measurable
  have mp : MeasurableSet pitches :=
    MeasurableSet.iUnion fun j => measurableSet_Icc.preimage
      (continuous_fst.toAdd.add continuous_const).measurable
  have pieces : (fun e => (S.shadow p U e)ᶜ) =
      (fun e => pitchesᶜ ∪ S.shadow p (band \ U) e) := by
    ext e z
    constructor
    · intro n
      by_cases hz : z ∈ pitches
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
        right
        refine ⟨j, ?_,fun k => n ⟨j,k⟩⟩
        simp only [band, Set.mem_ofPred_eq, hop_time]
        exact hj
      exact Or.inl hz
    · rintro hz ⟨i,u⟩
      have hi' := hb _ u
      rw [hop_time] at hi'
      rcases hz with hz|⟨j,v,n⟩
      · exact hz (Set.mem_iUnion.mpr ⟨i,hi'⟩)
      simp only [band, Set.mem_ofPred_eq, hop_time] at v
      have eq : j - i = 0 :=
        index_unique hl hi' (by simpa [sub_mul, add_assoc] using v)
      exact n ((sub_eq_zero.mp eq).symm ▸ u)
  rw [pieces]
  refine h.union hw (fun _ => mp.compl) (.shadow (mb.diff hs) lo hi hl fun _ hz => hz.1)
    ⟨S.aper C w p a b (F.restrict mp.compl), fun e _ => e.eeq_refl _⟩
    (h.shadowCase C a b hw (mb.diff hs) lo hi hl fun _ hz => hz.1)

private lemma realized (hm : S.Orbital p M) :
    Realized C a b w F M ∧ Realized C a b w F (fun e => (M e)ᶜ) := by
  induction hm with
  | shadow hs lo hi hl hb =>
    exact ⟨h.shadowCase C a b hw hs lo hi hl hb, h.complShadow C a b hw hs lo hi hl hb⟩
  | compl _ ih => simpa using ih.symm
  | inter m n i j =>
    refine ⟨h.inter hw m n i.1 j.1, ?_⟩
    simp only [Set.compl_inter]
    exact h.union hw m.compl.measurable n.compl i.2 j.2

public lemma pane_exact (hm : S.Orbital p M) (e : S.P.Eval p) (he : MeasurableSet (M e)) :
    e.eeq (S.pane C w p a b F M) (S.aper C w p a b (F.restrict he)) := by
  have k := (h.realized C a b hw hm).1
  unfold Realized at k
  rw [pane, dite_eq_left k]
  exact k.choose_spec e he

public lemma zone_exact {X} (hx : S.Split C F w X) :
    S.Zoned C w p a b F (S.sp C w p a b X) :=
  h.zone h.hp hw (fun _ hm e => h.pane_exact C a b hw hm e _) hx

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rehearsal
