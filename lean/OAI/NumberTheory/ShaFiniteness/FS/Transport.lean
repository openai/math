module

public import OAI.NumberTheory.ShaFiniteness.FS.Core
public import OAI.NumberTheory.ShaFiniteness.Flags.Restrict
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag
public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI

/-!
# Transport of good flags, independently per branch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS

open OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] {D : Script} (S : FS D) (s : S.menu)

def goodCuts : CompleteSublattice S.tape.Cut :=
  .ofClosed {X | S.Good X} S.good_bot S.good_top
    (fun _ _ h k => S.tie.sup h k) (fun _ _ h k => S.tie.inf h k)
    S.closed_good

abbrev Stock := WProd (fun _ : D.Br => S.goodCuts) (fun _ => ⟨1,one_pos⟩)

def weave (X : S.Stock) : (S.slot s).obj.Cut :=
  (S.slot s).patch fun σ => S.view s (X σ)

lemma weave_embed : Embed (s.val.width / D.g) (S.weave s) where
  nonneg := div_nonneg s.val.width_pos.le D.g_pos.le
  mono _ _ h := iSup_mono fun σ => (S.slot s).branch_mono _
    ((S.tie.view_le_view s (Subtype.property _) (Subtype.property _)).mpr (h σ))
  top := ((S.slot s).split_patch _).eq_of_branch_eq (S.slot s).split_top fun σ => by
    rw [(S.slot s).branch_patch]
    congr 1
    exact S.view_top s
  len_eq X := by
    rw [weave, ((S.slot s).split_patch _).len, WProd.len_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [(S.slot s).branch_patch, S.tie.len_branch s σ (X σ).property, one_mul]
    rfl
  inf X Y := by
    unfold weave
    let P := S.slot s
    refine (P.split_patch _).eq_of_branch_eq ((P.split_patch _).inf (P.split_patch _))
      fun σ => ?_
    rw [P.branch_inf σ (P.split_patch _) (P.split_patch _), P.branch_patch, P.branch_patch,
      P.branch_patch, ← P.branch_inf _ (S.tie.split _ (X σ).property)
      (S.tie.split _ (Y σ).property), ← S.tie.view_inf s (X σ).property (Y σ).property]
    rfl

variable [FlagTheory.{1}]

structure Transport (x : D.Br → F S.tape.Cut) (X : F (S.slot s).obj.Cut) : Prop where
  good (σ t) : S.Good (cut (x σ) t)
  split (t) : (S.slot s).Split (cut X t)
  branch (σ t) : (S.slot s).branch σ (cut X t) =
    (S.slot s).branch σ (S.view s (cut (x σ) t))

abbrev Exposes (x : F S.tape.Cut) := S.Transport s (fun _ => x)

lemma transport_stock (x : F S.Stock) :
    S.Transport s (fun σ => pushSub (WProd.get x σ)) (pushF (S.weave s) x) where
  good σ t := by
    rw [cut_pushSub]
    exact Subtype.property _
  split t := by
    rw [(S.weave_embed s).toPush.cut_push]
    exact (S.slot s).split_patch _
  branch σ t := by
    rw [(S.weave_embed s).toPush.cut_push, cut_pushSub, WProd.cut_get]
    exact (S.slot s).branch_patch σ _



variable {S} {x y : D.Br → F S.tape.Cut}

lemma exists_stock (h : ∀ σ t, S.Good (cut (x σ) t)) :
    ∃ z : F S.Stock, x = (fun σ => pushSub (WProd.get z σ)) := by
  have e (σ) : Lives S.goodCuts (x σ) := h σ
  exact ⟨WProd.join (fun σ => (e σ).restrict), funext fun σ => by
    rw [WProd.get_join, (e σ).pushSub_restrict]⟩

lemma exists_transport (h : ∀ σ t, S.Good (cut (x σ) t)) :
    ∃ X, S.Transport s x X := by
  obtain ⟨z,rfl⟩ := exists_stock h
  exact ⟨_, S.transport_stock s z⟩

variable {s} {X Y : F (S.slot s).obj.Cut}

namespace Transport

lemma unique (h : S.Transport s x X) (k : S.Transport s x Y) : X = Y :=
  cut_ext fun t => (h.split t).eq_of_branch_eq (k.split t) fun σ =>
    (h.branch σ t).trans (k.branch σ t).symm

lemma via (h : S.Transport s x X) :
    ∃ z : F S.Stock, x = (fun σ => pushSub (WProd.get z σ)) ∧ X = pushF (S.weave s) z := by
  obtain ⟨z,rfl⟩ := exists_stock h.good
  exact ⟨z, rfl, h.unique (S.transport_stock s z)⟩

lemma cadd (h : S.Transport s x X) (k : S.Transport s y Y) :
    S.Transport s (fun σ => cadd (x σ) (y σ)) (cadd X Y) := by
  obtain ⟨a,rfl,rfl⟩ := h.via
  obtain ⟨b,rfl,rfl⟩ := k.via
  rw [← (S.weave_embed s).push_cadd]
  convert S.transport_stock s (OAI.NumberTheory.HeckeWeil.AR.cadd a b) using 1
  ext1 σ
  rw [WProd.get_cadd]
  exact (S.goodCuts.embed.push_cadd ..).symm

lemma dist_sq_eq (h : S.Transport s x X) (k : S.Transport s y Y) :
    dist X Y ^ 2 =
      s.val.width / D.g * ∑ σ, dist (x σ) (y σ) ^ 2 := by
  obtain ⟨a,rfl,rfl⟩ := h.via
  obtain ⟨b,rfl,rfl⟩ := k.via
  rw [(S.weave_embed s).dist_push_sq, WProd.dist_sq_get]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  exact (S.goodCuts.embed.dist_push_sq
    (X := F S.goodCuts) (Y := F S.tape.Cut) ..).symm

lemma gap_eq (h : S.Transport s x X) (k : S.Transport s y Y) :
    gap X Y =
      s.val.width / D.g * ∑ σ, gap (x σ) (y σ) := by
  obtain ⟨a,rfl,rfl⟩ := h.via
  obtain ⟨b,rfl,rfl⟩ := k.via
  rw [(S.weave_embed s).gap_push, WProd.gap_get]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  exact (S.goodCuts.embed.gap_push
    (X := F S.goodCuts) (Y := F S.tape.Cut) ..).symm

lemma pair_eq (h : S.Transport s x X) (k : S.Transport s y Y) :
    pair X Y =
      s.val.width / D.g * ∑ σ, pair (x σ) (y σ) := by
  obtain ⟨a,rfl,rfl⟩ := h.via
  obtain ⟨b,rfl,rfl⟩ := k.via
  rw [(S.weave_embed s).pair_push, WProd.pair_get]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  exact (S.goodCuts.embed.pair_push
    (X := F S.goodCuts) (Y := F S.tape.Cut) ..).symm


open Function
variable {b : D.Bop}

lemma warped (h : S.Transport s x X) (hb : b.Rat)
    (he : ∀ σ, Bijective (S.tape.act (b σ)))
    (H : Bijective ((S.slot s).act b)) :
    S.Transport s (fun σ => warp (S.tape.act (b σ)) (x σ))
      (warp ((S.slot s).act b) X) where
  good σ t := by rw [cut_warp (he σ)]; exact (h.good σ t).map (hb σ)
  split t := by rw [cut_warp H]; exact (h.split t).map hb
  branch σ t := by
    rw [cut_warp H, cut_warp (he σ), (S.slot s).branch_act σ hb, h.branch σ,
      S.tie.view_map s (h.good σ t) (hb σ), (S.slot s).branch_vert σ (hb σ)]

lemma unwarped (h : S.Transport s x X) (hb : b.Rat)
    (he : ∀ σ, Bijective (S.tape.act (b σ)))
    (H : Bijective ((S.slot s).act b)) :
    S.Transport s (fun σ => unwarp (S.tape.act (b σ)) (x σ))
      (unwarp ((S.slot s).act b) X) := by
  have g σ t : S.Good (cut (unwarp (S.tape.act (b σ)) (x σ)) t) := by
    rw [cut_unwarp (he σ)]
    exact (h.good σ t).comap (hb σ)
  obtain ⟨Z,k⟩ := exists_transport s g
  have l := k.warped hb he H
  simp only [warp_unwarp] at l
  rwa [h.unique l, unwarp_warp]

end Transport

variable {x y : F S.tape.Cut}

lemma Exposes.shows (h : S.Exposes s x X) (t) :
    cut X t = S.view s (cut x t) :=
  (h.split t).eq_of_branch_eq (S.tie.split _ (h.good 1 t)) fun σ => h.branch σ t

lemma exposes_of (g : ∀ t, S.Good (cut x t))
    (e : ∀ t, cut X t = S.view s (cut x t)) : S.Exposes s x X where
  good _ := g
  split t := by rw [e]; exact S.tie.split _ (g t)
  branch σ t := by rw [e]

lemma exists_exposes (s : S.menu) (g : ∀ t, S.Good (cut x t)) :
    ∃ X, S.Exposes s x X :=
  exists_transport s (fun _ => g)

lemma Exposes.clip (h : S.Exposes s x X) (a b : ℝ) :
    S.Exposes s (clip x a b) (clip X a b) :=
  exposes_of
    (fun t => by
      rw [cut_clip]; split_ifs
      · exact S.good_top
      · exact h.good 1 t
      · exact S.good_bot)
    (fun t => by
      rw [cut_clip, cut_clip]; split_ifs
      · exact (S.view_top _).symm
      · exact h.shows t
      · exact (S.view_bot _).symm)

lemma Exposes.pairwise (h : S.Exposes s x X) (k : S.Exposes s y Y) :
    pair X Y = s.val.width * pair x y := by
  rw [h.pair_eq k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D.card_br,
    ← mul_assoc, div_mul_cancel₀ _ D.g_pos.ne']

end OAI.NumberTheory.ShaFiniteness.FS
