module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Levels
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps

/-!
# Power accounting for textures

Each pane reading, even with bonus, is a single port tag. Full heat/cold
pairings and power of each are explicit, as is total power.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

variable {A : Alphabet}

namespace Drum

variable (D : Drum A) {X : Alphabet} {S : Static} {C : Climate S} (hc : C.Valid)

include hc

theorem pair_tag (p : Port X D.body) :
    pairing (D.tag C p) (D.tag C p) = D.level X := by
  rw [tag, hc.pairing_tag, level, pow_two]

theorem pair_tag_full (p : Port X D.body) :
    pairing (D.tag C p) (D.full C) = D.level X := by
  rw [tag, full, hc.pairing_tag_trans, level, pow_two]

theorem pair_tag_cold (p : Port X D.body) :
    pairing (D.tag C p) (D.cold C) = -D.level X := by
  rw [tag, cold, hc.pairing_tag_trans, level]
  ring

theorem pair_full : pairing (D.full C) (D.full C) = D.f := by
  rw [full, hc.pairing_tag, f, level, pow_two]

theorem pair_cold : pairing (D.cold C) (D.cold C) = D.f := by
  rw [cold, hc.pairing_tag, f, level, neg_mul_neg, pow_two]

theorem pair_flip : pairing (D.full C) (D.cold C) = -D.f := by
  rw [full, cold, hc.pairing_tag, f, level]
  ring

theorem pair_low : pairing (D.low C) (D.low C) = D.l := D.pair_tag hc _

theorem pair_low_full : pairing (D.low C) (D.full C) = D.l := D.pair_tag_full hc _

theorem pair_low_cold : pairing (D.low C) (D.cold C) = -D.l := D.pair_tag_cold hc _

theorem tag_joint {Y : Alphabet} {p : Port X D.body} {q : Port Y D.body} (h : p.Apart q) :
    D.tag C h.pair = D.tag C p + D.tag C q := by
  have : h.pair.trans D.mount = (h.post D.mount).pair := by
    apply Port.ext
    intro a z
    simp only [Port.put_trans,Port.Apart.put_pair,Port.get_put,Port.put_put]
  unfold tag
  rw [this,hc.tag_joint]

end Drum

variable {D : Drum A} {L : Mill} {C : Climate L.S} {s : Side} {J : Type}

namespace Texture

variable (T : Texture L D s J)

open Classical in
def power (j : J) : ℝ :=
  D.level T.X + if T.Plus j then D.level D.bonus else 0

theorem page (b : Band) (j : J) (i : (T.pix b).pane) :
    ∃ Y : Alphabet, ∃ p : Port Y D.body,
      T.power j = D.level Y ∧
      ∀ (C : Climate L.S), C.Valid → T.tag C b j i = D.tag C p := by
  classical
  let p := (T.stroke b j).read i
  unfold power tag Stroke.tag
  by_cases h : T.Plus j
  · have e : p.Apart (.right ..) := (Port.apart _ _).pre_left _
    refine ⟨_,e.pair, ?_, fun C hc => ?_⟩
    · rw [ite_eq_left h,D.level_prod]
      rfl
    · rw [ite_eq_left h,D.tag_joint hc e]
      rfl
  · refine ⟨_,p, ?_, fun C _ => ?_⟩
    · rw [ite_eq_right h,add_zero]
      rfl
    · rw [ite_eq_right h,add_zero]

theorem power_bounds (j : J) : 0 ≤ T.power j ∧ T.power j ≤ D.f := by
  obtain ⟨_,p,h,_⟩ := T.page ⟨0,0,0⟩ j (Classical.arbitrary _)
  rw [h]
  exact ⟨D.level_nonneg _, D.level_le p⟩

theorem bonus_sum [Fintype J] (x : ℝ) [DecidablePred T.Plus] :
    (∑ j, if T.Plus j then x else 0) =
      (copies (Nat.card J) s - 1 : ℝ) * x := by
  classical
  cases s with
  | high => simp [Plus,copies]
  | low =>
    simp only [copies, sub_mul, one_mul]
    rw [eq_sub_iff_add_eq]
    have : (∑ j : J, if j = T.dummy then x else 0) = x := by simp
    nth_rw 2 [← this]
    rw [← Finset.sum_add_distrib]
    simp [Plus, ite_add_ite, Nat.card_eq_fintype_card]

theorem power_sum [Fintype J] (h : T.Size) :
    (∑ j, T.power j) = copies (Nat.card J) s * D.f - D.l := by
  classical
  simp only [power,Finset.sum_add_distrib]
  rw [T.bonus_sum, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  exact Drum.Size.power h

end Texture

/-- Pairings with self, full heat and full cold. -/
structure Meter {α : Type*} [PseudoMetricSpace α] [Zero α] (F C x : α) (a p : ℝ) : Prop where
  power : pairing x x = a^2 * p
  full : pairing x F = a * p
  cold : pairing x C = -(a * p)

lemma Drum.meter {X : Alphabet} {S : Static} {C : Climate S} (hc : C.Valid)
    (p : Port X D.body) : Meter (D.full C) (D.cold C) (D.tag C p) 1 (D.level X) where
  power := by rw [D.pair_tag hc,one_pow,one_mul]
  full := by rw [D.pair_tag_full hc,one_mul]
  cold := by rw [D.pair_tag_cold hc,one_mul]

section

variable {S : Static} {K : Sky} {F : Surface K S} {X : Shape K}

lemma Pixel.at_pitch (p : Pixel X) (h : F.SlotLaw) (hm : 0 < X.mass)
    {f g : p.pane → S.Flag A} {t : ℝ} (e : ∀ i, pairing (f i) (g i) = t) :
    pairing (p.paint F f) (p.paint F g) = t := by
  rw [Score2.pairing_eq, (p.split h).pair_eq]
  calc
    _ = ∑ i, p.wt i * t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [p.proj_paint h,p.proj_paint h,Screen.pair_play,←mul_assoc,p.wt_mul_rank h,
        ←Score2.pairing_eq,e]
    _ = _ := by rw [←Finset.sum_mul,p.sum_wt h hm,one_mul]

lemma Pixel.meter (p : Pixel X) (h : F.SlotLaw) (hm : 0 < X.mass)
    {f : p.pane → S.Flag A} {u v : S.Flag A} {a t : ℝ}
    (e : ∀ i, Meter u v (f i) a t) :
    Meter ((F.slot X).play u) ((F.slot X).play v) (p.paint F f) a t := by
  rw [←p.paint_const h,←p.paint_const h]
  exact ⟨p.at_pitch h hm (fun i => (e i).power), p.at_pitch h hm (fun i => (e i).full),
    p.at_pitch h hm (fun i => (e i).cold)⟩

lemma Meter.scale {Z : Screen S} {u v x : Z.Flag A} {p : ℝ} (h : Meter u v x 1 p)
    {a : ℝ} (ha : 0 ≤ a) : Meter u v (x.scale a) a p := by
  rw [←Score2.dilate_eq]
  constructor
  · rw [pairing_dilate _ _ ha,pairing_comm,pairing_dilate _ _ ha,h.power]; ring
  · rw [pairing_dilate _ _ ha,h.full]; ring
  · rw [pairing_dilate _ _ ha,h.cold]; ring

end

variable {b : Band}

private lemma pos (h : L.Works) (hb : b.Good) : 0 < (b.shape L.D s).mass := by
  rw [h.law.mass hb]
  exact hb.mp

theorem Texture.tag_meter (T : Texture L D s J) (hc : C.Valid)
    (j : J) (i : (T.pix b).pane) :
    Meter (D.full C) (D.cold C) (T.tag C b j i) 1 (T.power j) := by
  obtain ⟨_,p,hp,e⟩ := T.page b j i
  rw [e C hc, hp]
  exact Drum.meter hc _

theorem Texture.flag_meter (T : Texture L D s J) (h : L.Works) (hc : C.Valid)
    (hb : b.Good) (j : J) :
    Meter ((L.slot s b).play (D.full C)) ((L.slot s b).play (D.cold C))
      (T.flag C b j) (Nat.card J) (T.power j) :=
  ((T.pix b).meter h.sound.toSlotLaw (pos h hb) (T.tag_meter hc j)).scale (Nat.cast_nonneg _)

theorem Stroke.flag_meter (x : Stroke L D s b) (h : L.Works) (hc : C.Valid)
    (hb : b.Good) :
    Meter ((L.slot s b).play (D.full C)) ((L.slot s b).play (D.cold C))
      (x.flag C) 1 x.level :=
  x.pix.meter h.sound.toSlotLaw (pos h hb) (fun _ => Drum.meter hc _)

namespace Texture

open Finset
open scoped BigOperators

variable [Fintype J] [Nonempty J] {T : Texture L D s J} {r : Roster}

private lemma test_meter (w : L.S.Flag A) (price : J → ℝ)
    (hm : ∀ (i : r.row) (j : J),
      pairing (T.flag C (r.band i) j) ((L.slot s (r.band i)).play w) = Nat.card J * price j) :
    (T.recipe C r).board (.refl A) (L.F.board.play w) = ∑ j, price j := by
  unfold Recipe.board
  simp only [Beam.flag_play, Rack.run_refl]
  change (𝔼 i : r.row × J, pairing (T.flag C (r.band i.1) i.2)
    ((L.slot s (r.band i.1)).play w)) = _
  rw [← univ_product_univ, expect_product]
  simp only [hm,Nat.card_eq_fintype_card,←mul_expect,Fintype.card_mul_expect]
  simp

theorem Size.board_full (ht : T.Size) (h : L.Works) (hc : C.Valid)
    (hb : ∀ i, (r.band i).Good) :
    (T.recipe C r).board (.refl A) (L.F.board.play (D.full C)) =
      copies (Nat.card J) s * D.f - D.l := by
  rw [← T.power_sum ht]
  exact test_meter _ _ (fun i j => (T.flag_meter h hc (hb i) j).full)

theorem Size.board_cold (ht : T.Size) (h : L.Works) (hc : C.Valid)
    (hb : ∀ i, (r.band i).Good) :
    (T.recipe C r).board (.refl A) (L.F.board.play (D.cold C)) =
      -(copies (Nat.card J) s * D.f - D.l) := by
  rw [← T.power_sum ht, ← sum_neg_distrib]
  refine test_meter _ _ fun i j => ?_
  rw [mul_neg]
  exact (T.flag_meter h hc (hb i) j).cold

end Texture

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
