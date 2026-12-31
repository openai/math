module

public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# Bounded palettes

Quantitative consequences of the compact palette principle over a
belt:

* uniform upper and lower bounds for all slot-set vibrances;
* normalized players for the width-bounded gates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Vacuum

namespace Badges

private lemma w_nn (b : Badge) (c) : 0 ≤ b.width c := by
  unfold Badge.width
  split
  · exact b.pos.le
  · exact le_rfl

lemma dyes_nonneg (A : Badges) (f) : 0 ≤ A.dyes f :=
  fun _ => Rat.cast_nonneg.mpr (Finset.sum_nonneg (fun _ _ => w_nn ..))

lemma dyes_mono {A B : Badges} (e : A ⊆ B) (f) :
    A.dyes f ≤ B.dyes f :=
  fun _ => Rat.cast_le.mpr
    (Finset.sum_le_sum_of_subset_of_nonneg e fun _ _ _ => w_nn ..)

lemma dye_support {A : Badges} {c} : c ∈ A.face ↔ 0 < Vacuum.width A c := by
  rw [Vacuum.width, Rat.cast_pos, Badges.width,
    Finset.sum_pos_iff_of_nonneg (fun _ _ => w_nn ..), Badges.face,
    Finset.mem_image]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  by_cases h : b.col = c <;> simp [Badge.width,h,b.pos]

lemma dyes_cat {A B E : Badges} (w : CatWords A B E) (f) :
    E.dyes f = A.dyes f + B.dyes f := by
  ext c
  simp [dyes, width, ← w.eq, Finset.sum_union w.disj]

end Badges

variable {A B E : Badges} {f : Face} {Z : Finset ℕ} {δ R : ℝ}

namespace Supply.Face

lemma box {x : f → ℝ} (h : 0 ≤ x) (k : ∀ i, x i ≤ R)
    (hδ : 0 < δ → ∀ j ∈ Z, ∃ i : f, i.val.1 = j ∧ δ ≤ x i) :
    x ∈ f.paletteBox Z δ R := by
  refine ⟨⟨h,k⟩,fun j hj => ?_⟩
  have hh : 0 ≤ f.focus j x := by
    intro i
    rw [focus_apply]
    split <;> [exact h i; exact le_rfl]
  by_cases p : 0 < δ
  · obtain ⟨i,rfl,a⟩ := hδ p j hj
    refine le_trans ?_ (Finset.single_le_sum (fun c _ => hh c) (Finset.mem_univ i))
    rwa [focus_apply, ite_eq_left rfl]
  · exact (not_lt.mp p).trans (Finset.sum_nonneg (fun i _ => hh i))

lemma box_expand {x : f → ℝ} (h : x ∈ f.paletteBox Z δ R)
    {δ' R'} (hd : δ' ≤ δ) (hr : R ≤ R') : x ∈ f.paletteBox Z δ' R' :=
  ⟨⟨h.1.1,(h.1.2.trans fun _ => hr)⟩,fun j hj => hd.trans (h.2 j hj)⟩

lemma box_ctx (u : UpTo R A) :
    A.dyes f ∈ f.paletteBox Z 0 R :=
  box (A.dyes_nonneg f) (fun i => u i) (fun h => (lt_irrefl _ h).elim)

lemma box_payer (u : UpTo R A) (e : A.face ⊆ f) (s : A.slots = Z)
    (paid : Prop) (h : paid → Fat δ A) (b : Fat δ A ∨ Balanced A) :
    ∃ (t : ℝ) (x : f → ℝ), 0 < t ∧ t ≤ 1 ∧ (paid → t = 1) ∧ t • x = A.dyes f ∧
      x ∈ f.paletteBox Z (min δ (1/2)) (max R 1) := by
  have picks (d : ℝ) (hd : 0 < d) (a : Fat d A) (j) (hj : j ∈ Z) :
      ∃ i : f, i.val.1 = j ∧ d ≤ A.dyes f i := by
    obtain ⟨k,hk⟩ := a j (s ▸ hj)
    exact ⟨⟨_,e (Badges.dye_support.mpr (hd.trans_le hk))⟩,rfl,hk⟩
  by_cases a : Fat (min δ (1/2)) A
  · exact ⟨1,_,zero_lt_one,le_rfl,fun _ => rfl,one_smul ..,
      box (A.dyes_nonneg f) (fun i => le_max_of_le_left (u i)) (fun hd => picks _ hd a)⟩
  have nn (d) (g : Fat d A) : d < min δ (1/2) :=
    lt_of_not_ge fun hg => a (fun j hj => (g j hj).imp fun _ => le_trans hg)
  have nd : ¬Fat δ A := fun g => (nn _ g).not_ge (min_le_left ..)
  obtain ⟨w,wp,z,g⟩ := b.resolve_left nd
  refine ⟨w,w⁻¹ • A.dyes f,wp,?_,fun p => (nd (h p)).elim,smul_inv_smul₀ wp.ne' _,?_⟩
  · linarith [(nn _ g).trans_le (min_le_right ..)]
  refine box (smul_nonneg (inv_pos.mpr wp).le (A.dyes_nonneg f)) ?_ ?_
  · intro i
    refine le_max_of_le_right ?_
    change w⁻¹ * _ ≤ 1
    rw [inv_mul_le_iff₀ wp, mul_one]
    exact z i
  · intro _ j hj
    obtain ⟨i,ij,c⟩ := picks _ (half_pos wp) g j hj
    refine ⟨i, ij, (min_le_right ..).trans ?_⟩
    change _ ≤ w⁻¹ * _
    rw [le_inv_mul_iff₀ wp]
    simpa [div_eq_mul_inv] using c

end Supply.Face

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {D : Set (Terrain l y)} {t : Terrain l y}

namespace Terrain

lemma mem_swatch_of (h : t ∈ D) {x} (hx : x ∈ f.paletteBox Z δ R) :
    t.wash Z f x ∈ swatch D Z f δ R :=
  subset_closure ⟨_,h,_,hx,rfl⟩

def vivid (t : Terrain l y) (f : Face) (Z : Finset ℕ) (x : f → ℝ) :=
  S.vibrance (t.wash Z f x)

def hueRange (D : Set (Terrain l y)) (f : Face) (δ R : ℝ) : Set ℝ :=
  ⋃ Z ∈ f.slots.powerset, S.vibrance '' swatch D Z f δ R

lemma Weft.compact_swatch (h : Weft f D) : IsCompact (swatch D Z f δ R) := by
  obtain ⟨_,b,s⟩ := h.belt
  exact b.compact_swatch.of_isClosed_subset isClosed_closure (s ..)

lemma Weft.bold_swatch (h : Weft f D) {u} (hu : u ∈ swatch D Z f δ R) (hd : 0 < δ) :
    S.Bold p y u := by
  obtain ⟨_,b,s⟩ := h.belt
  exact b.bold_swatch (s _ _ _ hu) hd

lemma Weft.compact_hues (d : Weft f D) : IsCompact (hueRange D f δ R) :=
  (Finset.isCompact_biUnion _) (fun _ _ => d.compact_swatch.image S.continuous_vibrance)

lemma mem_hueRange (h : t ∈ D) (z : Z ⊆ f.slots) {x} (hx : x ∈ f.paletteBox Z δ R) :
    t.vivid f Z x ∈ hueRange D f δ R :=
  Set.mem_biUnion (Finset.mem_powerset.mpr z) ⟨_,mem_swatch_of h hx,rfl⟩

structure TintBounds (f : Face) (D : Set (Terrain l y)) where
  top : ℝ → ℝ
  low : ℝ → ℝ → ℝ
  top_pos R : 0 < top R
  low_pos δ R : 0 < low δ R
  /-- On palette box at threshold 0. -/
  above {t : _} (ht : t ∈ D) {Z : _} (z : Z ⊆ f.slots) {R : _} {x} :
    x ∈ f.paletteBox Z 0 R → t.vivid f Z x ≤ top R
  below {t : _} (ht : t ∈ D) {Z : _} (z : Z ⊆ f.slots) {δ R : _} {x} :
    0 < δ → x ∈ f.paletteBox Z δ R → low δ R ≤ t.vivid f Z x

lemma Weft.tint_bounds (d : Weft f D) : Nonempty (TintBounds f D) := by
  choose B hB using (fun R => (d.compact_hues (δ := 0) (R := R)).bddAbove)
  have lb (δ R : ℝ) : ∃ b > 0, 0 < δ → ∀ r ∈ hueRange D f δ R, b ≤ r := by
    by_cases h : 0 < δ ∧ (hueRange D f δ R).Nonempty
    · obtain ⟨b,hb,m⟩ := d.compact_hues.exists_isMinOn h.2 continuousOn_id
      refine ⟨b, ?_,fun _ _ hr => m hr⟩
      obtain ⟨_,_,u,hu,rfl⟩ := Set.mem_iUnion₂.mp hb
      exact (d.bold_swatch hu h.1).vibrance
    · exact ⟨1, one_pos,fun hd _ hr => (h ⟨hd,_,hr⟩).elim⟩
  choose b bp hb using lb
  refine ⟨⟨fun R => max 1 (B R), b, fun _ => lt_max_of_lt_left one_pos, bp, ?_,?_⟩⟩
  · exact fun ht _ z _ _ hx => (hB _ (mem_hueRange ht z hx)).trans (le_max_right ..)
  · exact fun ht _ z _ _ _ hd hx => hb _ _ hd _ (mem_hueRange ht z hx)

end Terrain

namespace Legend

variable {σ : Type} {L : Legend l y Z σ} {m : ℝ → ℝ → ℝ → ℝ} {ε : ℝ}

lemma Honest.vivid (h : L.Honest) (t : Terrain l y) (f : Face) (x) :
    L.O.gross (L.paint t f x) = t.vivid f Z x :=
  h.gross _

lemma width_cat (L : Legend l y Z σ) (t : Terrain l y) (w : CatWords A B E) :
    L.width t E = L.width t A + L.width t B := by
  have l : A.face ⊆ E.face := Finset.image_mono _ w.left
  have r : B.face ⊆ E.face := Finset.image_mono _ w.right
  rw [← L.paint_width t (show E.face ⊆ E.face from le_rfl), ← L.paint_width t l,
    ← L.paint_width t r, Badges.dyes_cat w, map_add]

lemma CarriesAll.box
    (c : L.CarriesAll f D m) (mp : ∀ δ R ε, 0 < m δ R ε)
    (h : L.Honest) (legal : t.Legal f) (ht : t ∈ D)
    (hd : 0 < δ) (he : 0 < ε)
    {a b : f → ℝ} (ha : a ∈ f.paletteBox Z 0 R)
    (hb : b ∈ f.paletteBox Z δ R) :
    ∃ g, (∀ i, g i ≤ ε) ∧ ((∀ j ∈ Z, (y j).Ordinary) → g = 0) ∧
      L.O.Couplet (L.paint t f a) (L.paint t f b) 0 g (m δ R ε) := by
  obtain ⟨g,v,hg,z,w,bill⟩ := c δ R ε hd he _ (Terrain.mem_swatch_of ht ha)
    _ (Terrain.mem_swatch_of ht hb)
  exact ⟨g,hg,z,.zero,⟨h.paint legal (Face.saturated hd hb),v,w⟩,
    mp ..,by rw [sub_zero]; exact bill⟩

end Legend

end OAI.NumberTheory.Langlands.LatticeModifications
