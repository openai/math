module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Boxes
public import OAI.NumberTheory.Langlands.HideDefs
public import OAI.NumberTheory.Langlands.BodyCopies
import OAI.ArithmeticGeometry.Langlands.Packing
import OAI.NumberTheory.Langlands.Hide

/-!
# Sharp boxes read suffixes

An estimate allowing conditioning on previous readings; thus the additive row test at
a point need only be additive along fibres. Used also with a fixed integer multiplicative
correction in rank comparison.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open NumberField

/-- Packing with logarithmic size. -/
private lemma log_pack
    {E : Type} [Field E] [NumberField E]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (c : Codec E K)
    {s : Set (𝓞 E)} {p : ℕ} (x : Word K p) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y ∈ s, c.red p y = x ∧ house (y : E) ≤ b * c.base ^ p) :
    s.Finite ∧ logSize s ≤ Module.finrank ℚ E * Real.log (2*b + 1) := by
  obtain ⟨hs,hsize⟩ := c.packing hb x h
  refine ⟨hs,?_⟩
  rcases Set.eq_empty_or_nonempty s with he | hne
  · rw [he, logSize_empty]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast (Set.ncard_pos hs).mpr hne) hsize

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

private lemma torsion_bound (d : Codec E L) {s m : ℕ} (hm : 0 < m) (w : Word L s) :
    logSize {y | m • y = w} ≤ Module.finrank ℚ E * Real.log (2 * (m*d.C) + 1) := by
  have hinj : Function.Injective (fun y : Word L s => m • d.τ y) := by
    intro x y h
    have h' : d.τ x = d.τ y := by
      apply mul_left_cancel₀ (show (m : 𝓞 E) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')
      simpa only [nsmul_eq_mul] using h
    exact (d.red_τ x).symm.trans ((congrArg (d.red s) h').trans (d.red_τ y))
  rw [← logSize_image hinj.injOn]
  refine (log_pack d w (mul_nonneg (by positivity) d.C_pos.le) ?_).2
  rintro _ ⟨y, (hy : m • y = w), rfl⟩
  refine ⟨by rw [map_nsmul, d.red_τ, hy], ?_⟩
  change house ((algebraMap _ E) _) ≤ _
  rw [map_nsmul, nsmul_eq_mul, house_nat_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (d.house_τ y) (by positivity)

variable {R W : Type} [CommRing R] [AddCommGroup W]
variable {red : 𝓞 E →+* R} {p s : ℕ}
variable {T : Tile R (Word K p) (Word L s)} {c : Codec E K}

private lemma suffix_bound (hT : Aligned c red T) (d : Codec E L)
    {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 0 < m) :
    logSize {z | InBox red (b * c.base ^ p) (T.inj (m • z))} ≤
      Module.finrank ℚ E * Real.log (2*b + 1) +
      Module.finrank ℚ E * Real.log (2 * (m*d.C) + 1) := by
  let S := {x : 𝓞 E | c.red p x = 0 ∧ house (x : E) ≤ b * c.base ^ p}
  obtain ⟨hS,hs⟩ := log_pack (s := S) c 0 hb (fun _ hx => hx)
  have hne : S.Nonempty := ⟨0, map_zero _,
    house_zero.le.trans (mul_nonneg hb (pow_nonneg c.base_pos.le _))⟩
  let f (x) := {z | m • z = T.suf (red x)}
  refine le_trans (b := logSize (⋃ x ∈ S, f x)) ?_ ?_
  · refine logSize_mono ?_
    rintro z ⟨x,hx,hx'⟩
    refine Set.mem_iUnion₂.mpr ⟨x, ⟨by rw [← hT.top, hx, T.top_inj], hx'⟩, ?_⟩
    show m • z = T.suf (red x)
    rw [hx, T.suf_inj]
  · exact (logSize_biUnion_le hne f _ (fun _ _ => torsion_bound d hm _) hS).trans
      (add_le_add hs le_rfl)

lemma Aligned.inBox (hT : Aligned c red T) (x) :
    InBox red (c.C * c.base ^ p) (T.sec x) :=
  ⟨c.τ x, (hT.sec x).symm, c.house_τ x⟩

/-- Additive when second term in H. -/
def Along {R : Type} [AddCommGroup R] (H : AddSubgroup W) (f : W → R) : Prop :=
  ∀ x, ∀ y ∈ H, f (x+y) = f x + f y

namespace Along
section
variable {R : Type} [AddCommGroup R]
variable {H : AddSubgroup W} {f : W → R}

lemma cong (hf : Along H f) (x y) (h : x-y ∈ H) : f x - f y = f (x-y) := by
  have e := hf y (x-y) h
  rw [add_sub_cancel, add_comm] at e
  exact sub_eq_iff_eq_add.mpr e

lemma zero (hf : Along H f) : f 0 = 0 := by simpa using hf 0 0 H.zero_mem

lemma neg (hf : Along H f) {x} (hx : x ∈ H) : f (-x) = -f x := by
  have h := hf (-x) x hx
  rw [neg_add_cancel, hf.zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end

lemma exists_box {H : AddSubgroup W} {f : W → R} (hf : Along H f) (red : 𝓞 E →+* R) {r : ℝ} (hr : 0 ≤ r) :
    ∃ A : Body W, ∀ x, x ∈ A ↔ x ∈ H ∧ InBox red r (f x) := by
  refine ⟨⟨{x | x ∈ H ∧ InBox red r (f x)}, ?_, ?_⟩, fun _ => Iff.rfl⟩
  · exact ⟨H.zero_mem, by rw [hf.zero]; exact .zero _ hr⟩
  · rintro x ⟨hx,h⟩
    exact ⟨H.neg_mem hx, by rw [hf.neg hx]; exact h.neg⟩

end Along

private lemma hide_union
    {A : Body W} [Finite W]
    (r : Reading W) (hd : r.diff ≤ A)
    {ι : Type} [Finite ι] {J : Set ι} (hne : J.Nonempty)
    (F : ι → Set W) (hc : ∀ i, ∀ x ∈ F i, ∀ y ∈ F i, r.part.same x y)
    (hF : ((A + A : Body W) : Set W) ⊆ ⋃ i ∈ J, F i) :
    r.hideCost A ≤ 2 * logSize J := by
  have h : (r.diff + A).vol ≤ logSize J + r.hidden := by
    have hd' : r.diff + A ≤ A + A := add_le_add hd le_rfl
    refine (Body.vol_mono hd').trans ((logSize_mono hF).trans ?_)
    refine logSize_biUnion_le hne F r.hidden fun i _ => ?_
    rcases Set.eq_empty_or_nonempty (F i) with he | ⟨x,hx⟩
    · rw [he, logSize_empty]; exact r.hidden_nonneg
    · rw [← r.logSize_cell x]
      refine logSize_mono (fun y hy => ?_)
      exact hc i x hx y hy
  have ha := r.hidden_le_vol_diff.trans (Body.vol_mono hd)
  unfold Reading.hideCost Body.drift
  linarith

/-- Reading containment criterion for a sharp suffix box. The error pays a constant
(for fixed codecs and m), plus order log of the radius multiplier b. -/
lemma Aligned.hide_suffix (hT : Aligned c red T) (d : Codec E L)
    {m : ℕ} (hm : 0 < m) {r b : ℝ}
    (hmin : 2 * m * (c.C * c.base ^ p) ≤ r) (hmax : r ≤ b * c.base ^ p)
    [Finite W] {H : AddSubgroup W} {f : W → R} (hf : Along H f)
    {A : Body W} (hA : ∀ x, x ∈ A ↔ x ∈ H ∧ InBox red r (m • f x))
    {κ : Type} [Finite κ] (q : Reading (κ → W))
    (hq : ∀ x y, q.part.same x y ↔
      ∀ k, x k - y k ∈ H ∧ T.suf (f (x k)) = T.suf (f (y k))) :
    q.hideCost (A.copies κ) ≤
      2 * (Nat.card κ * (Module.finrank ℚ E * Real.log (6*b + 1)
        + Module.finrank ℚ E * Real.log (2 * (m*d.C) + 1))) := by
  let := Fintype.ofFinite κ
  have hp : 0 < c.base ^ p := pow_pos c.base_pos _
  have hrad : 0 ≤ m * (c.C * c.base ^ p) := by
    have := c.C_pos
    positivity
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left (by linarith only [hrad,hmin,hmax]) hp
  let S := {z | InBox red (3*b * c.base ^ p) (T.inj (m • z))}

  have hS : 0 ∈ S := by
    change InBox _ _ _
    rw [smul_zero, map_zero]
    exact .zero _ (by positivity)
  let F (z : κ → Word L s) := {x : κ → W | ∀ k, x k ∈ H ∧ T.suf (f (x k)) = z k}
  let J : Set (κ → Word L s) := Set.univ.pi (fun _ => S)
  have hd : q.diff ≤ A.copies κ := by
    rintro _ ⟨x,y,hxy,rfl⟩ k
    obtain ⟨hk,e⟩ := (hq ..).mp hxy k
    apply (hA _).mpr
    refine ⟨hk, ?_⟩
    have he := congrArg (T.inj) e
    rw [T.inj_suf, T.inj_suf] at he
    rw [Pi.sub_apply, ← hf.cong (x k) (y k) hk,
      show f (x k) - f (y k) = T.sec _ - T.sec _ from sub_eq_sub_iff_sub_eq_sub.mp he]
    refine (((hT.inBox _).sub (hT.inBox _)).nsmul m).mono ?_
    linarith only [hmin]
  have hc : ∀ z, ∀ x ∈ F z, ∀ y ∈ F z, q.part.same x y :=
    fun _ _ hx _ hy => (hq ..).mpr fun k =>
      ⟨H.sub_mem (hx k).1 (hy k).1, (hx k).2.trans (hy k).2.symm⟩
  have hF : ((A.copies κ + A.copies κ : Body _) : Set _) ⊆ ⋃ z ∈ J, F z := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨(fun k => T.suf (f (x k + y k))), ?_, ?_⟩
    · intro k _
      change InBox _ _ _
      obtain ⟨_,hx'⟩ := (hA _).mp (hx k)
      obtain ⟨hyH,hy'⟩ := (hA _).mp (hy k)
      rw [map_nsmul, T.inj_suf, smul_sub]
      have hs : InBox red (r+r) (m • f (x k + y k)) := by
        rw [hf _ _ hyH, smul_add]
        exact hx'.add hy'
      exact (hs.sub ((hT.inBox _).nsmul _)).mono (by linarith only [hmin,hmax,hrad])
    · exact fun k => ⟨H.add_mem ((hA _).mp (hx k)).1 ((hA _).mp (hy k)).1, rfl⟩
  refine (hide_union (J := J) q hd ⟨0, fun _ _ => hS⟩ F hc hF).trans ?_
  unfold J
  rw [logSize_pi _ (fun _ => ⟨0,hS⟩), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
  rw [show 6*b = 2*(3*b) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (suffix_bound hT d (by positivity) hm) (by positivity)) (by norm_num)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
