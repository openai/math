module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pigment
import OAI.NumberTheory.Langlands.LimitTest
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Loss
import OAI.NumberTheory.Langlands.Ainf.GaussBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Proof of pigment calibration
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

open Analysis.Langlands ArithmeticGeometry.Langlands

open EN Period WChip Run.Stripe Filter
open scoped Ac

variable [Env] {r : Run} {W u : ℕ → PosReal} {w : r.Spring W}
  (t : w.Tank u)

omit [Env] in
private theorem price_bound (i) (y : Square.Xi)
    (hy : y.2 ∈ shell r.P.p (start r.P.p (r.base W i))) :
    (r.radius i (r.sample W i y) : ℝ) * r.fuel W u i ∈
      Set.Icc ((u i : ℝ) * price r.P.p y.2)
        ((1 + 1 / (i + 1 : ℝ)) * ((u i : ℝ) * price r.P.p y.2)) := by
  rw [mul_comm (u i : ℝ), Run.fuel_eq, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (r.sample_bounds W i y hy).1 (u i).2.le,
    mul_le_mul_of_nonneg_right (r.sample_bounds W i y hy).2 (u i).2.le⟩

omit [Env] in
private theorem killed (b : Bool) (ha : (r.P.sheet b).ell = r.P.p) (i) (x : r.Chip i b) :
    r.P.p ^ r.height i b • x = 0 := by
  rw [nsmul_eq_mul, Nat.cast_pow, ← ha, Word.pow_eq_zero, zero_mul]

variable [PatchTheorem]

private theorem nil {z} (hz : Nil r (r.fuel W u) z) :
    (t.patchbay.mac 1).map (t.hue z) = 0 := by
  rw [hue_apply]
  refine t.patchbay.map_lift_zero _ _ (hz.mono fun i hi => ?_)
  refine (w.chip i).paint_nil (r.First i) (r.sample W i) (1 * (u i : ℝ))
    (r.swatch i z) (killed false r.P.first_ell i) ?_
  intro k
  obtain ⟨x, hx, he⟩ := hi (r.radius i k)
  refine ⟨x, ?_, he⟩
  rintro y hy rfl
  rw [one_mul]
  exact hx.mono (price_bound i y hy).1

private theorem teich {c} (hc : 0 ≤ c) {z} (hz : Teich r (r.fuel W u) c z) (h : ℝ) :
    ((t.patchbay.mac h).map (t.hue z)).range = t.patchbay.S.W.drop h h c ⊤ := by
  rw [hue_apply]
  refine (t.patchbay.rep_range ..).threshold hc ?_
  intro ε hε
  have hs : ∀ᶠ i : ℕ in UFrame.omega.f, (c + ε/2) * (1 + 1/(i+1 : ℝ)) ≤ c + ε := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left
      UFrame.omega_le_atTop
    exact ((ht.const_add 1).const_mul (c + ε/2)).eventually
      (ge_mem_nhds (by linarith))
  filter_upwards [hz (ε/2) (by positivity), hs] with i hi hsi
  refine (w.chip i).paint_teich (r.First i) (r.sample W i) (h * u i)
    (r.swatch i z) (mul_nonneg (le_max_left ..) (u i).2.le)
    (mul_nonneg (add_nonneg hc hε.le) (u i).2.le) ?_
  intro k
  obtain ⟨x, hlo, hhi, he⟩ := hi (r.radius i k)
  obtain ⟨d, hd⟩ := exists_depth r.P.p hhi.ne_zero
  refine ⟨x, d, hd, he, ?_⟩
  rintro y hy rfl
  have hb := price_bound (u := u) i y hy
  have hpos := mul_nonneg (u i).2.le (price_pos r.P.p y.2).le
  rw [mul_assoc, mul_assoc]
  constructor
  · rcases le_total 0 (c - ε) with hce|hce
    · rw [max_eq_right hce]
      exact le_trans (mul_le_mul (by linarith) hb.1 hpos (by linarith))
        (hd.deep_iff.mp hlo)
    · rw [max_eq_left hce, zero_mul]
      exact depth_nonneg (x := x) hd
  · apply (hd.shallow_iff.mp hhi).trans
    refine (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsi hpos

omit [Env] [PatchTheorem] in
private theorem adjust (p : ℕ) [hp : Fact p.Prime] (h ε : ℝ) (hh : 0 < h) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 0 < n → ∀ (e u : PosReal) (z : AinfC p),
      Ainf.Low (n / ((e : ℝ)*u)) z (δ * n) →
      Ainf.Low (n / (p * (h * (u : ℝ) * e))) z (ε * n / (2 * p)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  let C := max 1 (1 / (p * h))
  have hc : 1 ≤ C := le_max_left ..
  have hc' := zero_lt_one.trans_le hc
  refine ⟨ε / (2 * p) / C, by positivity, ?_⟩
  intro n hn e u z hz
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have he := e.2
  have hu := u.2
  have h1 := hz.scale (by positivity) hc
  rw [← mul_assoc, mul_div_cancel₀ _ hc'.ne', div_mul_eq_mul_div] at h1
  refine h1.down (by positivity) ?_
  calc
    _ = 1 / (p * h) * (n / ((e : ℝ) * u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

variable (lam : ∀ b, (r.P.sheet b).ell = r.P.p → ∀ i,
  Laminated (w.geo i) r.P.p (r.height i b) (r.Chip i b))

include lam

private theorem shallow (b : Bool) (ha : (r.P.sheet b).ell = r.P.p)
    [∀ i, PPow r.P.p (r.Chip i b)]
    (z : ∀ i, r.Grid i → AinfC r.P.p)
    (hz : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in UFrame.omega.f, ∀ k,
      Ainf.Low (r.height i b / r.fuel W u i) (z i k) (ε * r.height i b)) :
    IsUnit (t.patchbay.lift (t.X b) (t.X b) (fun i =>
      (w.chip i).paint (r.sample W i) (r.Chip i b) (z i))) := by
  apply t.patchbay.lift_unit
  intro h hh ε hε
  obtain ⟨δ, hδ, adj⟩ := adjust r.P.p h ε hh hε
  filter_upwards [hz δ hδ] with i hi
  have hl := lam b ha i
  rw [Run.fuel_eq] at hi
  have h0 := (w.chip i).paint_loss (mul_pos hh (u i).2) hl (r.sample W i)
    (fun k => adj (r.height i b) hl.pos _ _ _ (hi k))
  have hp : 0 < (r.P.p : ℝ) := by exact_mod_cast r.P.prime.out.pos
  have hn : 0 < (r.height i b : ℝ) := by exact_mod_cast hl.pos
  rw [show 2 * (ε * (r.height i b : ℝ) / (2 * r.P.p)) / r.height i b * r.P.p = ε by
    field_simp] at h0
  exact h0

omit lam in
private theorem shade_zero (b) (x)
    (hx : ∀ᶠ i in UFrame.omega.f, w.color b i (x i) = 0) :
    t.shade b x = 0 :=
  (t.shade_apply b x).trans ((t.patchbay.lift_congr _ _ hx).trans (map_zero _))

omit lam in
private theorem deep (b) (ha : (r.P.sheet b).ell = r.P.p)
    (x : ℕ → unitBall (Tilt r.P.p (Cp r.P.p)))
    (hx : ∀ d, ∀ᶠ i in UFrame.omega.f, Deep r.P.p (x i).val (d * r.fuel W u i)) :
    t.shade b (fun i => Paint.scalar _ (WittVector.teichmuller _ (x i))) = 0 := by
  apply t.patchbay.S.W.mor_ext
  intro h
  rw [AF.map_zero, shade_apply]
  refine t.patchbay.map_lift_zero _ _ ((hx (max 0 h * r.P.p)).mono fun i hi => ?_)
  have := ppow (r.P.sheet b) (r.height i b) ha
  unfold color
  rw [palette_scalar _ _ _ ha]
  apply (len_faithful _).rk_eq_zero.mp
  apply (len_faithful _).sb_eq_zero.mpr
  rw [← Mor.push_top]
  change (((w.chip i).actAt (r.Chip i b) (h * (u i : ℝ)) _)).push ⊤ = ⊥
  rw [← (w.chip i).val_flat (r.Chip i b)]
  have hf := valid_flat r.P.p (start r.P.p (r.base W i)) (h * u i)
  apply (w.chip i).teich_bot _ hf
  filter_upwards [hf.band, hf.top] with y hy hy' hne
  apply hi.mono
  refine (mul_le_mul hy' (price_mem _ (hy hne)).2 (price_pos ..).le
    (le_max_left ..)).trans_eq ?_
  rw [Run.fuel_eq, show max 0 (h * (u i : ℝ)) = max 0 h * (u i : ℝ) by
    rw [max_mul_of_nonneg _ _ (u i).2.le, zero_mul]]
  ring

private theorem pigment_of : t.Pigment where
  truth b := {
    away_zero ha x h := t.shade_zero b x (h.mono fun i hi => by
      rw [color, palette_away _ _ _ ha, hi, map_zero])
    adic_zero ha x h := t.shade_zero b x (h.mono fun i hi => by
      rw [color, palette_adic _ _ _ ha, hi, map_zero])
    height ha := t.shade_zero b _ (.of_forall fun i => by
      have := ppow (r.P.sheet b) (r.height i b) ha
      rw [map_pow, map_natCast]
      apply (w.geo i).socket.W.mor_ext
      intro h
      rw [AF.map_zero, ← AF.endHom_apply, map_pow, map_natCast,
        ← map_natCast ((w.chip i).actAt (r.Chip i b) h), ← map_pow]
      exact (w.chip i).annihilates (killed b ha i) h)
    deep := t.deep b
    shallow ha x hx := by
      have : ∀ i, PPow r.P.p (r.Chip i b) := fun i => ppow (r.P.sheet b) _ ha
      have hu := t.shallow lam b ha (fun i _ => x i)
        (fun ε hε => (hx ε hε).mono fun _ h _ => h)
      rw [shade_apply]
      convert hu using 2
      funext i
      rw [color, palette_scalar _ _ _ ha, paint_const]
  }
  soft {z} hz := by
    rw [hue_apply]
    exact t.shallow lam false r.P.first_ell (fun i => r.swatch i z)
      (fun ε hε => (hz ε hε).mono fun i hi k => hi (r.radius i k))
  nil := t.nil
  teich hc hz := t.teich hc hz

omit lam

omit [PatchTheorem] in
private theorem laminated (w : r.Spring W) (b : Bool)
    (ha : (r.P.sheet b).ell = r.P.p) (i : ℕ) :
    Laminated (w.geo i) r.P.p (r.height i b) (r.Chip i b) := by
  have hn := r.c.height_pos (r.t_pos i) b
  let f : r.Chip i b →+ r.Chip i b := nsmulAddMonoidHom r.P.p
  refine ⟨hn, killed b ha i, f.ker, inferInstance, inferInstance,
    f.ker.subtype, Subtype.val_injective,
    (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩), ?_⟩
  let K := (r.P.sheet b).K
  let g : r.Chip i b →+ Word K 1 :=
    (Word.reduce (show 1 ≤ r.height i b from hn)).toAddMonoidHom
  have he : g.ker = f.range := by
    ext y
    change g y = 0 ↔ ∃ x, r.P.p • x = y
    rw [← ha]
    constructor
    · obtain ⟨a, rfl⟩ := Word.mk_surjective y
      intro h
      have h' : Word.mk 1 a = Word.mk 1 0 := by simpa [g] using h
      rw [Word.mk_eq_iff_dvd, pow_one, sub_zero] at h'
      obtain ⟨x, rfl⟩ := h'
      exact ⟨Word.mk _ x, by rw [map_mul, map_natCast, nsmul_eq_mul]⟩
    · rintro ⟨x, rfl⟩
      rw [map_nsmul, nsmul_eq_mul, ← pow_one (((r.P.sheet b).ell : ℕ) : Word K 1),
        Word.pow_eq_zero, zero_mul]
  have hc : Nat.card f.ker = Nat.card (Word K 1) := by
    have hf := f.ker.card_mul_index
    rw [AddSubgroup.index_ker] at hf
    have hg := g.ker.card_mul_index
    have hs : g.range = ⊤ := AddMonoidHom.range_eq_top.mpr (Word.reduce_surjective hn)
    rw [AddSubgroup.index_ker, he, hs, AddSubgroup.card_top, mul_comm] at hg
    exact mul_right_cancel₀ Nat.card_pos.ne' (hf.trans hg.symm)
  rw [w.rates, w.rates, div_right_comm _ _ (r.height i b : ℝ)]
  have hl : logCard f.ker = logCard (Word K 1) := congrArg (fun n : ℕ => Real.log n) hc
  congr 1
  change logCard f.ker = logCard (Word (r.P.sheet b).K (r.height i b)) / _
  rw [hl, r.P.logCard_word b, r.P.logCard_word b, Nat.cast_one, one_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end OAI.NumberTheory.Langlands.WeightMonodromy.Well.Tank

namespace OAI.NumberTheory.Langlands.WeightMonodromy

public theorem pigmentTheorem : PigmentTheorem where
  pigment t := t.pigment_of (Well.Tank.laminated _)

end OAI.NumberTheory.Langlands.WeightMonodromy
