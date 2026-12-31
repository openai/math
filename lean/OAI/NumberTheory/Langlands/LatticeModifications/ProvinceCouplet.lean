module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Bearer
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceSwatch

/-!
# Couplets

Two players in the same cue, the second a payer, and their sum.
Moreover the payer width/fee can be scaled at will in this assertion,
all within the same cue. We give criteria:

 * Raising the fee a little above a hot fee;
 * Width on a single ray or dominating coordinatewise;
 * Compact bearing, uniform aperture over a palette box in a belt.
   Along the payer ray, the fee is bounded by a constant (which
   can be made arbitrarily small at the expense of the aperture
   absorbed by the other player) times the payer's scale.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Pillar Supply Filter
open scoped Topology

namespace Pillar.Orchard

variable {σ : Type} (O : Orchard σ)

structure Couplet (x y : σ → ℝ) (a f : O.Fee) (m : ℝ) : Prop where
  valid : O.Valid a
  payer : O.Live y f
  pos : 0 < m
  pays : O.weak (m • y - x) (m • f - a)

variable {O} {x y : σ → ℝ} {a f : O.Fee} {m r : ℝ}

lemma Couplet.mono (h : O.Couplet x y a f m) (s : O.Sound)
    (b : m ≤ r) : O.Couplet x y a f r where
  valid := h.valid
  payer := h.payer
  pos := h.pos.trans_le b
  pays := by
    rw [← sub_add_cancel r m]
    simpa only [add_smul, add_sub_assoc] using
      s.weak_add (s.weak_smul h.payer.weak (sub_nonneg.mpr b)) h.pays

section
variable {ok : Badges → Prop} {width : Badges → σ → ℝ} {A : Badges}

lemma Couplet.first (h : O.Couplet x y a f m) (n : ¬O.credit)
    (ha : ok A) (hx : width A = x) :
    (O.cue ok width y f).plays A a m :=
  ⟨ha, h.valid, h.valid.nonneg n, h.pos, hx.symm ▸ h.pays⟩

lemma Live.hit (h : O.Live y f) (n : ¬O.credit)
    (hp : 0 < r) (ha : ok A) (hy : width A = r • y) :
    (O.cue ok width y f).hits A (r • f) r :=
  ⟨ha, h.valid.smul hp.le, (h.valid.smul hp.le).nonneg n, hp, hy.symm, rfl⟩

lemma Couplet.second (h : O.Couplet x y a f m) (n : ¬O.credit)
    (hp : 0 < r) (ha : ok A) (hy : width A = r • y) :
    (O.cue ok width y f).hits A (r • f) r :=
  h.payer.hit n hp ha hy

lemma Couplet.total (h : O.Couplet x y a f m) (n : ¬O.credit)
    (hp : 0 ≤ r) (ha : ok A) (hz : width A = x + r • y) :
    (O.cue ok width y f).plays A (a + r • f) (m+r) := by
  have v := h.valid.add (h.payer.valid.smul hp)
  refine ⟨ha,v,v.nonneg n,add_pos_of_pos_of_nonneg h.pos hp,?_⟩
  simpa [hz, add_smul] using h.pays

end

lemma Sound.raise_couplet (s : O.Sound) (n : ¬O.credit)
    (x : σ → ℝ) (ha : O.Valid a) (hf : O.Live y f) {ε : ℝ} (he : 0 < ε) :
    ∃ (g F : O.Fee) (m : ℝ), 1 ≤ m ∧ f ≤ g ∧ g ≤ F ∧ F ≤ addC f ε ∧
      ∀ᶠ u : (σ → ℝ) × _ in 𝓝 (x,y), O.wide u.2 →
        O.hot u.2 g ∧ O.Couplet u.1 u.2 a F m := by
  obtain ⟨g,F,m,hm,hg,fg,c,e,v,k⟩ := s.tune n hf ha.mem x ε he
  refine ⟨g,F,m,hm,fg,c,e,?_⟩
  filter_upwards [k,(continuous_snd.tendsto (x,y)).eventually (s.hot_nhds hg)]
    with u z hu w
  exact ⟨hu,ha,⟨w,v,z.1⟩,lt_of_lt_of_le zero_lt_one hm,z.2⟩

end Pillar.Orchard

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {Z : Finset ℕ} {σ : Type}
  {L : Legend l y Z σ} {f : Face} {D : Set (Terrain l y)}
  {t : Terrain l y}

namespace Legend

variable {m r ε δ R : ℝ}

lemma Honest.gross_scale (h : L.Honest) {x : σ → ℝ} (u : S.Tints Z)
    (e : r • x = L.mix u) (hr : r ≠ 0) :
    L.O.gross (r • x) = L.O.gross x * r ^ L.O.dim := by
  have e' : x = L.mix (r⁻¹ • u) := by rw [map_smul, ← e, inv_smul_smul₀ hr]
  obtain ⟨w,rfl⟩ : ∃ w, x = L.mix w := ⟨_,e'⟩
  rw [← map_smul, h.gross, h.gross, h.dim, mul_comm]
  exact S.vibrance_smul r w

lemma Honest.gross_pos (h : L.Honest) {u : S.Tints Z} (hu : S.Bold p y u) :
    0 < L.O.gross (L.mix u) :=
  h.gross u ▸ hu.vibrance

/-- Exact couplet at zero fees if one width-vector dominates
the other (after scaling). -/
lemma Honest.exact_couplet (h : L.Honest) (legal : t.Legal f)
    (a b : f → ℝ) (hb : ∀ j ∈ Z, 0 < f.focus j b)
    (dom : a ≤ r • b) (rm : r < m) (hm : 0 < m) :
    L.O.Couplet (L.paint t f a) (L.paint t f b) 0 0 m where
  valid := .zero
  payer := h.free.live (h.paint legal hb)
  pos := hm
  pays := by
    rw [smul_zero, sub_zero, ← map_smul, ← map_sub]
    refine h.free (h.paint legal fun j hj => ?_)
    rw [show m • b - a = (m-r) • b + (r • b - a) by rw [sub_smul]; abel,
      map_add, map_smul]
    refine add_pos_of_pos_of_nonneg (smul_pos (sub_pos.mpr rm) (hb j hj)) ?_
    intro i
    rw [Face.focus_apply]
    split
    · exact sub_nonneg.mpr dom i
    · exact le_rfl

/-- Uniform aperture for a given palette budget. -/
def Carries (L : Legend l y Z σ) (f : Face) (D : Set (Terrain l y))
    (δ R ε m : ℝ) : Prop :=
  ∀ u ∈ Terrain.swatch D Z f 0 R, ∀ v ∈ Terrain.swatch D Z f δ R, L.Bears u v m ε

lemma Honest.carries (h : L.Honest) (c : L.Calm)
    (d : Terrain.Belt f D) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ m in atTop, L.Carries f D δ R ε m := by
  have hk : IsCompact (Terrain.swatch D Z f 0 R ×ˢ Terrain.swatch D Z f δ R) :=
    d.compact_swatch.prod d.compact_swatch
  filter_upwards [h.bears_compact c hk (fun _ hu => d.bold_swatch hu.2 hd) he]
    with m b u hu v hv using b (u,v) ⟨hu,hv⟩

lemma Carries.couplet (c : L.Carries f D δ R ε m) (h : L.Honest)
    {I : Type} {U : UFrame I} {T : I → Terrain l y} (k : t.Climate U f T)
    (d : ∀ᶠ i in U.f, T i ∈ D)
    (hd : 0 < δ) (hm : 0 < m)
    {a b : f → ℝ} (ha : a ∈ f.paletteBox Z 0 R)
    (hb : b ∈ f.paletteBox Z δ R) :
    ∃ g, (∀ i, g i ≤ ε) ∧ ((∀ j ∈ Z, (y j).Ordinary) → g = 0) ∧
      L.O.Couplet (L.paint t f a) (L.paint t f b) 0 g m := by
  obtain ⟨g,v,p,z,w,bill⟩ := c _ (k.swatch d ha) _ (k.swatch d hb)
  exact ⟨g,p,z,.zero,⟨h.paint k.toLegal (Face.saturated hd hb),v,w⟩,hm,by rw [sub_zero]; exact bill⟩

end Legend
end OAI.NumberTheory.Langlands.LatticeModifications
