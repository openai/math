module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill.MarkerRect
public import OAI.NumberTheory.Langlands.ED.Code.Slices
public import OAI.NumberTheory.Langlands.ED.Code.Matching

/-!
# Extracting coordinates from complete books

Rectangular interaction in degree one forces commutation.
Diagonal membership then gives both the pair relation and
the mixed additivity condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill

open ED ED.Torsion ED.Code Filter

variable [Division] [TorsionData] [Phases]
variable {R : Type} [Ring R] [Algebra K0 R]

/-- Scalar entries in ordinary finite codes (diagonal target in
the case of opposite directions). -/
def bare : Book R := fun d u => {
  carrier := {f | ∀ L : R →ₗ[K0] K0, (fun s => L (f s)) ∈ code d u}
  zero_mem' := fun L => by simp; exact (code d u).zero_mem
  add_mem' := fun hf hg L => by simp; exact (code d u).add_mem (hf L) (hg L)
  smul_mem' := fun a _ hf L => by simp; exact (code d u).smul_mem a (hf L)
}

lemma mem_bare [UnaryLaws] {d u} {f : P → R} {ι : Type} (L : ι → R →ₗ[K0] K0)
    (hl : ∀ a b, (∀ i, L i a = L i b) → a = b)
    (hf : ∀ i, (fun s => L i (f s)) ∈ code d u) :
    f ∈ bare d u := by
  obtain ⟨g, hg⟩ := (LinearMap.pi L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => hl _ _ (congrFun h)))
  have h x : g (fun i => L i x) = x := LinearMap.congr_fun hg x
  intro M
  simpa only [LinearMap.comp_apply, h] using
    slice_mem (F := fun s i => L i (f s)) hf (M.comp g)

set_option backward.isDefEq.respectTransparency.types false in
lemma detect_bare [TorsionLaws] [UnaryLaws] : Detect (bare (R := R)) := by
  intro d hd u f hf L
  let w s := L (f s)
  have ex (a) : ∃ g : code d u, ∀ s, thetaFn (s-a) ≠ 0 → w s = g.val s := by
    obtain ⟨g, ⟨hg, he⟩, -⟩ := code_div (hf a L) (Net.one a).inj (by
      intro i
      change L (thetaFn (a-a) • f a) = 0
      rw [theta_self, zero_smul, map_zero])
    simp [Net.one] at hg
    refine ⟨⟨_,hg⟩, fun s ht => ?_⟩
    have hs := he s
    simp only [put_apply, map_smul, smul_eq_mul, Net.one, Fintype.prod_unique] at hs
    rw [mul_comm, mul_left_inj' ht] at hs
    exact hs
  choose g hg using ex
  have eq (a b) : g a = g b := by
    have : NeZero (d.toNat+1) := ⟨by omega⟩
    obtain ⟨t, ht, h, -⟩ := exists_generic (Fin (d.toNat+1))
      (((gen_add (-a)).eventually theta_not_zero_gen).and
        ((gen_add (-b)).eventually theta_not_zero_gen)) gen_not_period
    apply eval_injective u ht (by simp; omega)
    exact funext fun i =>
      (hg a _ (by simpa [sub_eq_add_neg] using (h i).1)).symm.trans
        (hg b _ (by simpa [sub_eq_add_neg] using (h i).2))
  have hw : w = (g 0).val := by
    funext s
    obtain ⟨a, ht⟩ := (theta_gen s).exists
    rw [eq 0 a]
    exact hg a s ht
  change w ∈ _
  rw [hw]
  exact (g 0).property

/-- First word normalized to be the identity. -/
structure Spot (B : Book R) (F : P → R) : Prop where
  complete : Complete B
  mem : F ∈ B 1 0
  norm : F 0 = 1

variable {A B D : Book R} {F G H : P → R}

lemma Complete.spot (h : Complete B) : ∃ F, Spot B F := by
  obtain ⟨F, hf, he⟩ := ((h zero_lt_one).fits 0).interp (Net.one 0) (fun _ => 1)
  exact ⟨_, h, hf, he ()⟩

namespace Spot

lemma shift (h : Spot A F) (a) : (fun s => F (s+a)) ∈ A 1 a := by
  simpa using (h.complete zero_lt_one).shift h.mem a

lemma form (h : Spot A F) {f} (hf : f ∈ A 1 0) (s) :
    f s = F s * f 0 :=
  congrFun (((h.complete zero_lt_one).fits 0).uniq (Net.one 0) hf
    ((h.complete zero_lt_one).right h.mem (f 0)) (fun _ => by simp [Net.one, h.norm])) s

lemma unit (h : Spot A F) (s) : IsUnit (F s) := by
  obtain ⟨f, hf, he⟩ := ((h.complete zero_lt_one).fits 0).interp (Net.one s) (fun _ => 1)
  have he : f s = 1 := he ()
  have h₁ : F s * f 0 = 1 := (h.form hf s).symm.trans he
  have t := ((h.complete zero_lt_one).fits 0).uniq (Net.one s) h.mem
    ((h.complete zero_lt_one).right hf (F s)) (fun _ => by simp [Net.one, he])
  exact ⟨⟨_, _, h₁, (congrFun t 0).symm.trans h.norm⟩, rfl⟩

lemma inversion (h : Spot A F) (k : Spot B G) (hi : Inversion A B 1) (s) :
    G s = F (-s) := by
  have hm := hi h.mem
  rw [neg_zero] at hm
  simpa [h.norm] using (k.form hm s).symm

lemma commute (h : Spot A F) (k : Spot B G) (hr : Rect A B D 1 1) (s t) :
    Commute (F s) (G t) := by
  obtain ⟨f, ha, hb, -, he⟩ := hr 0 0 (Net.one 0) (Net.one 0) (fun _ _ => 1)
  have hz : f 0 0 = 1 := he () ()
  have ha' (s t) : f s t = F s * f 0 t := h.form (ha t) s
  have hb' (s t) : f s t = G t * f s 0 := k.form (hb s) t
  have hr := ha' s t
  rw [hb' 0 t, hb' s t, ha' s 0, hz, mul_one, mul_one] at hr
  exact hr.symm

lemma diagonal (h : Spot A F) (k : Spot B G) (hr : Rect A B D 1 1) (a b) :
    (fun s => F (s+a) * G (s+b)) ∈ D 2 (a+b) := by
  refine (hr.complete ((h.complete zero_lt_one).fits a) ((k.complete zero_lt_one).fits b)
    (Net.one 0) (Net.one 0) (f := fun s t => F (s+a) * G (t+b)) ?_ ?_).2
  · exact fun _ => (h.complete zero_lt_one).right (h.shift a) _
  · exact fun _ => words_eq ((k.complete zero_lt_one).right (k.shift b) _)
      (fun _ => h.commute k hr _ _)

lemma relation (h : Spot A F) (k : Spot B G) (hi : Inversion A B 1)
    (hr : Rect A B bare 1 1) (u) (L : R →ₗ[K0] K0) :
    (fun s => L (F s * F (u-s))) ∈ code 2 (-u) := by
  have he s : -(s + -u) = u-s := by ring
  simpa only [zero_add, add_zero, h.inversion k hi, he] using h.diagonal k hr 0 (-u) L

lemma div [TorsionLaws] (h : Spot A F) {f} (hf : f ∈ A 2 0) {t} (ht : f t = 0) :
    ∃ c, ∀ s, f s = thetaFn (s-t) • (F (s+t) * c) := by
  obtain ⟨r, hr⟩ := (Net.one t).fresh_gen.exists
  have hθ : thetaFn (r-t) ≠ 0 :=
    fun e => hr () (red_eq_iff.mpr (theta_zero_iff.mp e))
  obtain ⟨c, hc⟩ : ∃ c, f r = thetaFn (r-t) • (F (r+t)*c) := by
    obtain ⟨a,ha⟩ := h.unit (r+t)
    exact ⟨↑(a⁻¹)*((thetaFn (r-t))⁻¹ • f r),
      by rw [← ha, Units.mul_inv_cancel_left, smul_inv_smul₀ hθ]⟩
  have hm := (h.complete zero_lt_one).put_mem ((h.complete zero_lt_one).right (h.shift t) c) t
  rw [sub_self] at hm
  refine ⟨c, congrFun (((h.complete (by decide)).fits 0).uniq ((Net.one t).cons hr) hf hm ?_)⟩
  rintro (_|_)
  · exact hc
  · change f t = thetaFn (t-t) • _
    rw [ht, theta_self, zero_smul]

lemma add [TorsionLaws] (h : Spot A F) (k : Spot B G) (l : Spot D H)
    (hr : Rect A B D 1 1)
    (hf : ∀ s t, Commute (F s) (F t)) (hg : ∀ s t, Commute (G s) (G t))
    (hh : ∀ s t, Commute (H s) (H t))
    (a b s r t) :
    thetaFn (r-t) • (H (r+t) * fayDiff F G a b s t) =
      thetaFn (s-t) • (H (s+t) * fayDiff F G a b r t) := by
  have mem (u c) : (fun s => (F (s+u) * G (s-u)) * c) ∈ D 2 0 := by
    have := h.diagonal k hr u (-u)
    rw [add_neg_cancel] at this
    simpa only [sub_eq_add_neg] using (l.complete (by decide)).right this c
  have hm : (fun s => fayDiff F G a b s t) ∈ D 2 0 :=
    (D _ _).sub_mem (mem _ _) (mem _ _)
  have cp (u v) := h.commute k hr u v
  have ht : fayDiff F G a b t t = 0 := by
    rw [fayDiff, sub_eq_zero]
    exact (((hf ..).mul_right (cp ..)).mul_left
      ((cp ..).symm.mul_right (hg ..))).eq
  obtain ⟨c, hc⟩ := l.div hm ht
  rw [hc, hc, mul_smul_comm, mul_smul_comm, smul_comm,
    ← mul_assoc, (hh ..).eq, mul_assoc]

end Spot

variable [TorsionLaws] [PhaseLaws] [Compatible] [UnaryLaws] {n : Type}

theorem extract (M : (n → ℤ) → Book R) (Q : (n → ℤ) → ℤ)
    (hz : M 0 = bare) (hQ : ∀ p, p ≠ 0 → 0 < Q p)
    (hc : ∀ p, p ≠ 0 → ∀ d, Q p ≤ d → Chapter (M p) d)
    (hi : ∀ p, p ≠ 0 → ∀ d, Q p ≤ d → Q (-p) ≤ d → Inversion (M p) (M (-p)) d)
    (hs : ∀ p q, p ≠ 0 → q ≠ 0 → ∃ d e, Q p ≤ d ∧ Q q ≤ e ∧
      (p+q ≠ 0 → Q (p+q) ≤ d+e) ∧
      SurfaceAt (M p d 0) (M q e 0) (M (p+q) (d+e)) d e) :
    ∃ F : (n → ℤ) → P → R, Coordinates F ∧
      (∀ p, p ≠ 0 → ∀ s, IsUnit (F p s)) ∧
      (∀ p, p ≠ 0 → ∀ d, Q p ≤ d → ∀ (u a : P), ∀ g ∈ code (d-1) (u-a),
        (fun s => g s • F p (s+a)) ∈ M p d u) := by
  classical
  let N p := if p = 0 then bare else fill (M p) (Q p)
  have high {p d} (h : p ≠ 0 → Q p ≤ d) : N p d = M p d := by
    by_cases hp : p = 0
    · subst p; simp [N,hz]
    · simpa [N,hp] using fill_high (M p) (h hp)
  have c {p} (hp : p ≠ 0) : Complete (N p) := by
    simpa [N,hp] using fill_complete (hc p hp)
  have nz : N 0 = bare := by simp [N]
  have det p : Detect (N p) := by
    by_cases hp : p = 0
    · rw [hp,nz]; exact detect_bare
    · exact (c hp).detect
  have inv {p} (hp : p ≠ 0) : Inversion (N p) (N (-p)) 1 := by
    let d := max (Q p) (Q (-p))
    refine fun {_ _} hf => inversion_low (c hp) (c (neg_ne_zero.mpr hp)) (m := d) ?_ zero_lt_one
      (le_trans (Int.add_one_le_iff.mpr (hQ p hp)) (le_max_left ..)) hf
    unfold Inversion
    rw [high (fun _ => le_max_left ..), high (fun _ => le_max_right ..)]
    exact hi p hp d (le_max_left ..) (le_max_right ..)
  have rect {p q} (hp : p ≠ 0) (hq : q ≠ 0) :
      Rect (N p) (N q) (N (p+q)) 1 1 := by
    obtain ⟨d,e,hd,he,hm,h⟩ := hs p q hp hq
    have hd' := (hQ p hp).trans_le hd
    have he' := (hQ q hq).trans_le he
    refine Rect.low (SurfaceAt.rect ?_ (c hp hd') (c hq he') hd' he')
      (c hp) (c hq) (det _) hd' he'
    rwa [high (fun _ => hd), high (fun _ => he), high hm]
  choose! F spot using fun p hp => (c (p := p) hp).spot
  have cm {p q} (hp : p ≠ 0) (hq : q ≠ 0) :=
    (spot p hp).commute (spot q hq) (rect hp hq)
  have co : Coordinates F := {
    commute := cm
    pair := fun {p} hp => {
      commute := cm hp hp
      deck := fun x _ hl => by
        simpa [multiplier] using (c hp zero_lt_one).deck (spot p hp).mem x hl
      relation := by
        have hn := neg_ne_zero.mpr hp
        exact (spot p hp).relation (spot _ hn) (inv hp) (by simpa [nz] using rect hp hn)
    }
    norm := fun hp => (spot _ hp).norm
    neg := fun hp => (spot _ hp).inversion (spot _ (neg_ne_zero.mpr hp)) (inv hp)
    add := fun hp hq hn => (spot _ hp).add (spot _ hq) (spot _ hn) (rect hp hq)
      (cm hp hp) (cm hq hq) (cm hn hn)
  }
  refine ⟨F, co, fun _ hp => (spot _ hp).unit, fun p hp d hd u a g hg => ?_⟩
  rw [← high (fun _ => hd)]
  have := (hQ _ hp).trans_le hd
  simpa using (c hp).mul_mem zero_lt_one ((spot _ hp).shift a) (by omega) hg

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill
