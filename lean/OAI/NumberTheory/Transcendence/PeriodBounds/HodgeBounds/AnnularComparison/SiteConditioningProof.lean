module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.SiteConditioning
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedDigitsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.ImageSizes


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.SiteConditioning

open Equiv Real DigitWindows OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Alphabet

variable [Digit] {I X Y A : Type} [Fintype I] [Alphabet X] [Alphabet Y]
  {K : Region} {m : X ≃ (I → Word K) × A} {e : Y ≃ (I → Word K)}
  {p : Perm (X × Y)} {M : Matrix I I ℤ}

lemma bound [DecidableEq I] (hne : M.det ≠ 0) :
    0 < size K M ∧ size K M ≤ M.det.natAbs := by
  refine ⟨Nat.card_pos, ?_⟩
  unfold size stamp
  rw [← opZ_region]
  exact opZ_ker _ _ hne

public lemma symmetry (f : X → A) (p : Perm X) :
    (unif _).CE f (f ∘ p) = (unif _).CE (f ∘ p) f := by
  conv_lhs => rw [← map_unif p.symm, Law.CE_map, Function.comp_assoc, self_comp_symm,
    Function.comp_id]
  exact entropyCost_forward f p

lemma back (h : X × Y → A) (p : Perm (X × Y)) : Back h p :=
  ⟨(congrArg (·.map h) (map_unif p).symm).trans (Law.map_map ..), (symmetry h p).symm⟩

lemma tag_for (K : Region) (M : Matrix I I ℤ) :
    ∃ t : Columns I K → (stamp K M).ker, ∀ {x y}, stamp K M x = stamp K M y → t x = t y → x = y := by
  let q := AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := (stamp K M).ker)
  exact ⟨fun x => (q x).2, fun h ht => q.injective (Prod.ext
    ((QuotientAddGroup.quotientKerEquivRange _).injective (Subtype.ext h)) ht)⟩

omit [Alphabet Y] in
lemma after (hc : CrossCold K m e p M) {V T : Type} [Alphabet V]
    (s : Y ≃ V × T) (t : T) :
    width (Columns I K) - log (size K M) ≤ shannon (Prod.snd ∘ p ∘ given s t) := by
  have : Alphabet A := Alphabet.of_dvd (Y := X) (by
    rw [Nat.card_congr m, Nat.card_prod]; exact dvd_mul_left ..)
  let f := stamp K M
  obtain ⟨tag,decode⟩ := tag_for K M
  let main := Prod.snd ∘ p ∘ given s t
  let more (z : X × V) := (tag (m z.1).1, (m z.1).2, z.2)
  have hi : Function.Injective (fun z => (main z, more z)) := by
    rintro ⟨x,v⟩ ⟨x',v'⟩ h
    obtain ⟨hx,h⟩ := Prod.mk.inj h
    obtain ⟨ht,h⟩ := Prod.mk.inj h
    obtain ⟨ha,hv⟩ := Prod.mk.inj h
    obtain rfl : v = v' := hv
    refine Prod.ext (m.injective (Prod.ext ?_ ha)) rfl
    refine decode ?_ ht
    have := hc x x' (s.symm (v,t)) ha
    change (p (x,_)).2 = (p (x',_)).2 at hx
    rw [hx, sub_self, eq_comm, neg_eq_zero, map_sub, sub_eq_zero] at this
    exact this
  have h := (shannon_pair_le main more).trans (add_le_add le_rfl (shannon_le_target more))
  rw [shannon_injective hi, width_prod, width_congr m, width_prod,
    width_prod _ (A × V), width_prod A] at h
  change _ - width (↥f.ker) ≤ shannon main
  linarith only [h]

omit [Alphabet X] [Alphabet Y] in
lemma flow {Z : Type} [Alphabet Z] (c : ℤ) (y : Z → X × Y) (b : ℝ)
    (hf : width (Columns I K) - b ≤ shannon (Prod.snd ∘ y)) (e : Y ≃ Columns I K) :
    Spring K I c b (shannon (Prod.snd ∘ y)) (shannon (high K e c ∘ y)) := by
  have loss : shannon (Prod.snd ∘ y) ≤
      shannon (high K e c ∘ y) + width (Columns I (K.low c)) := by
    let low z := (cutExt K e c (y z).2).1
    rw [add_comm]
    refine le_trans (shannon_mono ?_) ((shannon_pair_le low (high K e c ∘ y)).trans
      (add_le_add (shannon_le_target low) le_rfl))
    exact fun _ _ h => (cutExt K e c).injective h
  refine ⟨hf, loss, ?_, shannon_le_target _⟩
  rw [K.width_chop I c] at hf
  linarith only [loss,hf]

lemma ce_prod (f : X × Y → A) :
    (unif _).CE f Prod.fst =
      (unif X).avg (fun x => shannon (fun y => f (x,y))) := by
  rw [unif_prod]
  exact (unif X).CE_addVar (fun _ => unif Y) f

lemma ce_given {V T : Type} [Alphabet V] [Alphabet T]
    (s : Y ≃ V × T) (f : X × Y → A) :
    (unif _).CE f (observe s) =
      (unif T).avg (fun t => shannon (f ∘ given s t)) := by
  let e : T × (X × V) ≃ X × Y :=
    (prodComm ..).trans ((prodAssoc ..).trans ((Equiv.refl _).prodCongr s.symm))
  have ho : observe s ∘ e = Prod.fst := by
    ext z; exact congrArg Prod.snd (s.apply_symm_apply _)
  rw [← map_unif e, Law.CE_map, ho, ce_prod]
  rfl

lemma avg {T : Type} [Alphabet T] {c : ℤ} {b : ℝ} {f h : T → ℝ}
    (hp : ∀ t, Spring K I c b (f t) (h t)) :
    Spring K I c b ((unif T).avg f) ((unif T).avg h) := by
  constructor
  · exact ((unif T).avg_const _).symm.trans_le ((unif T).avg_mono fun t _ => (hp t).full)
  · rw [← (unif T).avg_const (width _), ← Law.avg_add]
    exact (unif T).avg_mono fun t _ => (hp t).loss
  · exact ((unif T).avg_const _).symm.trans_le ((unif T).avg_mono fun t _ => (hp t).gain)
  · exact ((unif T).avg_mono fun t _ => (hp t).upper).trans ((unif T).avg_const _).le

lemma cold (hc : CrossCold K m e p M) (c : ℤ) :
    Details K e p c M := by
  refine ⟨back .., back .., ?_, fun s t => flow _ (p ∘ given s t) _ (after hc s t) e⟩
  intro V T _ _ s
  rw [ce_given, ce_given]
  exact avg fun t => flow _ (p ∘ given s t) _ (after hc s t) e

lemma ce_snd (f : X × Y → A) :
    (unif _).CE f Prod.snd =
      (unif Y).avg (fun y => shannon (fun x => f (x,y))) := by
  rw [← map_unif (prodComm Y X), Law.CE_map]
  exact ce_prod _

lemma shear (hc : IsShear K m e p M) (c : ℤ) :
    (unif _).CE (high K e c ∘ p) Prod.snd =
      (unif _).CE (high K e c) (Prod.snd ∘ p) := by
  conv_rhs => rw [← map_unif p.symm, Law.CE_map, Function.comp_assoc,
    self_comp_symm, Function.comp_id]
  rw [ce_snd, ce_snd]
  refine Law.avg_congr fun y _ => ?_
  obtain ⟨h,k⟩ := (RetainedCoordinates.theorem_retainedCoordinates K I).shifted hc y
  have eq := congrArg (fun r => r.map (RetainedCoordinates.high K c)) (h.trans k.symm)
  simp only [Law.map_map] at eq
  exact congrArg Law.ent eq

omit [Alphabet X] [Alphabet Y] in
lemma ambiguity [DecidableEq I] {N : ℕ} (hp : Made true K m e p N) :
    ∃ (B : Type) (tag : Y → B), Finite B ∧ Nat.card B ≤ N ∧
      ∀ (x : X) (y y' : Y), (p (x,y)).1 = (p (x,y')).1 → tag y = tag y' → y = y' := by
  obtain ⟨M,hn,hd,h⟩ := hp
  change CrossHot .. at h
  obtain ⟨tag,key⟩ := tag_for K M
  refine ⟨_, tag ∘ e, inferInstance, (bound hn).2.trans hd, fun x y y' hx ht => ?_⟩
  have := (h x y y').symm
  rw [hx, sub_self, neg_eq_zero, map_sub, sub_eq_zero] at this
  exact e.injective (key this ht)

omit [Digit] in
public theorem main : Claims := by
  intro _ I X Y A _ _ _ K e p c _ m
  refine ⟨fun _ => bound, fun _ h => cold h c, fun _ h => shear h c, ?_⟩
  intro N hm U f hf x h
  obtain ⟨B, tag, _, hn, see⟩ := ambiguity hm
  have : Nonempty B := Nonempty.map tag inferInstance
  let g := f ∘ hotInput K e c x h
  let t l := tag (hotInput K e c x h l).2
  have hi : Function.Injective (fun l => (g l, t l)) := by
    intro l k hl
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hl
    have hv := see x (hotInput K e c x h l).2 (hotInput K e c x h k).2 (hf h₁) h₂
    exact congrArg Prod.fst ((cutExt K e c).symm.injective hv)
  refine ⟨sub_nonneg.mpr (shannon_le_width _), sub_le_iff_le_add'.mpr ?_⟩
  rw [← shannon_injective hi]
  exact (shannon_pair_le g t).trans (add_le_add le_rfl <|
    (shannon_le_target t).trans (Real.log_le_log
      (by exact_mod_cast Nat.card_pos) (by exact_mod_cast hn)))

open LimitStatistics

-- Glint proof now via pointwise law.
public lemma lit [DecidableEq I] (c : ℤ) {N : ℕ} (hm : Made true K m e p N) :
    Glint K e p N c := by
  refine ⟨ambiguity hm, ?_⟩
  intro Z f hf
  let r : (X × (I → Word (K.high c))) × (I → Word (K.low c)) ≃ X × Y :=
    (prodAssoc ..).trans ((Equiv.refl X).prodCongr
      ((prodComm ..).trans (cutExt K e c).symm))
  have ho : seeHot K e c ∘ r = Prod.fst := by
    funext z
    have h := congrArg Prod.snd ((cutExt K e c).apply_symm_apply (z.2,z.1.2))
    exact Prod.ext rfl h
  let law := unif (X × (I → Word (K.high c)))
  have ht := (main K e p c m).hot N hm f hf
  rw [← map_unif r, Law.CE_map, ho, ce_prod, ← law.avg_const (length ..), ← Law.avg_sub]
  exact ⟨law.avg_nonneg fun z _ => (ht z.1 z.2).1, law.avg_le fun z _ => (ht z.1 z.2).2⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.SiteConditioning
