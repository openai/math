module
public import OAI.NumberTheory.Langlands.WindowTight
public import OAI.NumberTheory.Langlands.RawPP.Model.RelModel
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.ObsBasic

/-! Whole-wire arrows and link graphs. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slot

open scoped Ac

variable {C : Ac} {X Y Z Z' U : C}

/-- Equality in an ambient quotient. -/
def link (S : RawPP C) (a : Mor X Z) (b : Mor Y Z) (K : S.pred Z) :
    S.pred (bip X Y) :=
  S.pre (bip.desc a (-b)) K

section
variable {S : PP C} {R R' : S.pred (bip X Y)} {T : S.pred (bip Y Z)}

lemma total (h : S.dom R = ⊤) (x) :
    ∃ y, S.model.mem R (S.model.pair x y) := by
  simp [← S.model.mem_dom, h]

lemma sends_zero (h : S.mulVal R = ⊥) {y} :
    S.model.mem R (S.model.pair 0 y) ↔ y = 0 := by
  rw [← S.model.mem_mulVal, h, S.model.mem_bot]

lemma seq_arrow (h : IsArrow S.toRawPP R) (h' : IsArrow S.toRawPP T) :
    IsArrow S.toRawPP (S.seq R T) := by
  constructor
  · apply top_unique
    simp only [pp_chase]
    intro x _
    obtain ⟨y,hy⟩ := total h.1 x
    obtain ⟨z,hz⟩ := total h'.1 y
    exact ⟨z,y,hy,hz⟩
  · apply bot_unique
    simp only [pp_chase]
    rintro z ⟨y,hy,hz⟩
    obtain rfl := (sends_zero h.2).mp hy
    exact (sends_zero h'.2).mp hz

lemma functional (h : S.mulVal R = ⊥) {x y y'}
    (hy : S.model.mem R (S.model.pair x y)) (hy' : S.model.mem R (S.model.pair x y')) :
    y = y' := by
  rw [← sub_eq_zero, ← sends_zero h]
  simpa only [S.model.pair_sub_pair, sub_self] using S.model.sub_mem hy hy'

lemma arrow_eq (h : IsArrow S.toRawPP R) (h' : IsArrow S.toRawPP R')
    (hle : R ≤ R') : R = R' := by
  apply le_antisymm hle
  simp only [pp_chase]
  intro x y hy
  obtain ⟨y',hy'⟩ := total h.1 x
  rw [functional h'.2 hy (S.model.mono hle hy')]
  exact hy'
end

section
variable (S : PP C) (a : Mor X Z) (b : Mor Y Z) (K : S.pred Z)

lemma pair_link (x y) :
    S.model.mem (link S.toRawPP a b K) (S.model.pair x y) ↔
      S.model.mem K (S.model.act a x - S.model.act b y) := by
  simp only [link, pp_chase, sub_eq_add_neg]

lemma ker_link : S.ker (link S.toRawPP a b K) = S.pre a K := by
  simp [pp_chase, pair_link]

lemma mulVal_link : S.mulVal (link S.toRawPP a b K) = S.pre b K := by
  simp only [pp_chase, pair_link, map_zero, zero_sub, implies_true]

lemma ran_link : S.ran (link S.toRawPP a b K) = S.pre b (K ⊔ S.map a ⊤) := by
  simp only [pp_chase, pair_link, true_and]
  intro y
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,_, S.model.neg_mem hx,⟨x,rfl⟩, by simp⟩
  · rintro ⟨z,_,hz,⟨x,rfl⟩,he⟩
    exact ⟨x, by rw [← he]; simpa using S.model.neg_mem hz⟩

lemma link_post (u : Mor Z Z') (K' : S.pred Z') :
    link S.toRawPP (a ≫ₐ u) (b ≫ₐ u) K' =
      link S.toRawPP a b (S.pre u K') := by
  simp only [pp_chase, pair_link, map_sub, implies_true]

lemma graph_link (f : Mor U X) :
    S.seq (S.graph f) (link S.toRawPP a b K) = link S.toRawPP (f ≫ₐ a) b K := by
  simp [pp_chase, pair_link]

lemma link_cancel (h : S.pre a K = ⊥) : link S.toRawPP a a K = S.graph (aid _) := by
  simp only [pp_chase, pair_link]
  intro x y
  rw [← map_sub, ← S.model.mem_pre, h, S.model.mem_bot, sub_eq_zero]

variable {b K}

lemma arrow_link (he : K ⊔ S.map b ⊤ = ⊤) (hm : S.pre b K = ⊥) :
    IsArrow S.toRawPP (link S.toRawPP a b K) := by
  refine ⟨top_unique ?_, (mulVal_link ..).trans hm⟩
  simp only [pp_chase, pair_link, true_implies]
  intro x
  have he' : S.model.mem (K ⊔ S.map b ⊤) (S.model.act a x) := by simp [he]
  simp only [pp_chase] at he'
  obtain ⟨z,_,hz,⟨y,_,rfl⟩,hy⟩ := he'
  exact ⟨y, by simpa [← hy]⟩
end

lemma seq_link {S : PP C} {a : Mor X Z} {b : Mor Y Z} {c : Mor Y Z'} {d : Mor U Z'}
    {K K'} (h : IsArrow S.toRawPP (link S.toRawPP a b K))
    (h' : IsArrow S.toRawPP (link S.toRawPP c d K'))
    {V : C} {a' : Mor X V} {d' : Mor U V} {D}
    (he : IsArrow S.toRawPP (link S.toRawPP a' d' D))
    (u : Mor Z V) (v : Mor Z' V)
    (hu : K ≤ S.pre u D) (hv : K' ≤ S.pre v D)
    (ha : a ≫ₐ u = a') (hd : d ≫ₐ v = d') (hbc : b ≫ₐ u = c ≫ₐ v) :
    S.seq (link S.toRawPP a b K) (link S.toRawPP c d K') =
      link S.toRawPP a' d' D := by
  subst a' d'
  apply arrow_eq (seq_arrow h h') he
  simp only [S.le_iff, S.model.forall_bip, S.model.pair_mem_seq, pair_link]
  rintro x z ⟨y,hy,hz⟩
  have hx' := S.model.mono hu hy
  have hz' := S.model.mono hv hz
  rw [S.model.mem_pre, map_sub, ← S.model.act_seq, ← S.model.act_seq] at hx' hz'
  rw [hbc] at hx'
  simpa only [sub_add_sub_cancel] using S.model.add_mem hx' hz'

section
variable {S P : RankPP C}

lemma arrow_len {R : S.pred (bip X Y)} (h : IsArrow S.toRawPP R) :
    S.len R = S.len (⊤ : S.pred X) := by
  simp [← S.len.mulVal_add_dom R, h.1, h.2]

lemma arrow_obs (o : Obs S P)
    {R : S.pred (bip X Y)} {R' : P.pred (bip X Y)}
    (h : IsArrow S.toRawPP R) (h' : IsArrow P.toRawPP R') (hle : o.sp R ≤ R') :
    o.sp R = R' := by
  suffices hs : P.len (o.sp R) = P.len R' from by
    by_contra hne
    exact (P.strict (hle.lt_of_ne hne)).ne hs
  rw [o.len, arrow_len h, ← o.len, arrow_len h', o.sp_top]

lemma link_obs (o : Obs S P) {a : Mor X Z} {b : Mor Y Z} {K}
    (h : IsArrow S.toRawPP (link S.toRawPP a b K))
    (h' : IsArrow P.toRawPP (link P.toRawPP a b (o.sp K))) :
    o.sp (link S.toRawPP a b K) = link P.toRawPP a b (o.sp K) :=
  arrow_obs o h h' (o.sp_pre_le ..)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Slot
