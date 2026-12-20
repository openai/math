module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Shield

/-!
# Distinguished representatives

For a horizontal class, fixed level and exponent, choose a light
representative with leading coefficient one. Among those bounded
at all cusps by a fixed bound, maximize the q-order. The result is
unique (for that bound). This will be used for descent.


-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open UpperHalfPlane Filter
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped Manifold

variable {p : Primes} {w v : V p} {f g : QG → Divs p}
variable {N k : ℕ} {x y : X} {F G : ℍ → ℂ}

namespace FieldChart

def Cover (x : X) (B : ℝ) : Prop :=
  ∀ γ, far (sgAct γ x) ≤ B

lemma cover_exists (x : X) : ∃ B, 1 ≤ B ∧ Cover x B := by
  obtain ⟨B,hB⟩ := ((finite_sg_orbit x).image far).bddAbove
  exact ⟨max 1 B,le_max_left .., fun γ =>
    (hB (Set.mem_image_of_mem far ⟨γ,rfl⟩)).trans (le_max_right ..)⟩

variable [NeZero N] {B : ℝ}

lemma shell_large (hl : Light x) (hn : x ≠ 0) :
    1 ≤ far (∏ y ∈ shell x, y) := by
  by_contra! h
  have l : Light (∏ y ∈ shell x, y) := lightAlg.prod_mem (by
    intro y hy
    obtain ⟨γ,rfl⟩ := mem_shell.mp hy
    exact hl.rat _)
  have ne : ∏ y ∈ shell x, y ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro y hy
    obtain ⟨γ,rfl⟩ := mem_shell.mp hy
    exact (map_ne_zero _).mpr hn)
  obtain ⟨c,hc⟩ := l.constant_level_one (full_one_iff.mpr <| by
    intro γ; rw [map_prod]; exact prod_shell id _ γ) h.le
  rw [← hc] at ne h
  exact h.ne (far_const ((map_ne_zero _).mp ne))

lemma cover_lower (N : ℕ) [NeZero N] (hb : 1 ≤ B) :
    ∃ i : ℤ, ∀ x ∈ full N, Light x → x ≠ 0 → Cover x B → notch N ^ i ≤ far x := by
  classical
  obtain ⟨s,hs⟩ := finite_sg N
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B ^ s.card) (notch_gt N)
  refine ⟨-(k:ℤ),fun x hx hl hn c => ?_⟩
  have size : ((shell x).erase x).card ≤ s.card := by
    refine (Finset.card_le_card (Finset.erase_subset ..)).trans ?_
    have sub := shell_subset hx hs
    rw [← Finset.coe_image,Finset.coe_subset] at sub
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  rw [zpow_neg,zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos (one_pos.trans (notch_gt N)) k)]
  apply (shell_large hl hn).trans
  rw [map_prod, ← Finset.mul_prod_erase _ _ (mem_shell_self _)]
  apply mul_le_mul_of_nonneg_left _ (far.nonneg _)
  refine le_trans ?_ ((pow_le_pow_right₀ hb size).trans hk.le)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun y _ => far.nonneg y)
  intro y hy
  obtain ⟨γ,rfl⟩ := mem_shell.mp (Finset.mem_of_mem_erase hy)
  exact c γ

structure Bottom (N k : ℕ) (w : V p) (x : X) (B : ℝ) : Prop extends Shield N k w x where
  cover : Cover x B
  clean : shine x = 1
  minimal {y : X} : Shield N k w y → Cover y B → far x ≤ far y

omit [NeZero N] in
lemma Shield.clean (s : Shield N k w x) (cx : Cover x B) :
    ∃ y, Shield N k w y ∧ Cover y B ∧ shine y = 1 ∧ far y = far x := by
  let d := (shine x)⁻¹
  have xn := (map_ne_zero shine).mpr s.rep.ne
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.pos_of_ne_zero (pp_nz p k))
  have dn : d ≠ 0 := inv_ne_zero xn
  have cn : constX c ≠ 0 := (map_ne_zero _).mpr (fun h => dn (by rw [← hc,h,zero_pow (pp_nz p k)]))
  refine ⟨x * constX d, ?_,?_,?_,by rw [map_mul,far_const dn,mul_one]⟩
  · rw [← hc,map_pow]
    exact ⟨s.rep.shift cn,s.horiz.mul (.nth (constX_mem_full ..) cn),
      s.light.mul ((Light.const _).pow _)⟩
  · intro γ
    rw [sgAct,map_mul,ratAct_const,map_mul,far_const dn,mul_one]
    exact cx γ
  · rw [map_mul,shine_const]
    exact mul_inv_cancel₀ xn

lemma Shield.bottom (s : Shield N k w x) :
    ∃ y B, Bottom N k w y B := by
  obtain ⟨B,hb,cx⟩ := cover_exists x
  let P := fun i : ℤ => ∃ y, Shield N k w y ∧ Cover y B ∧ far y = notch N ^ i
  obtain ⟨low,b⟩ := cover_lower N hb
  have bd (i) : P i → low ≤ i := by
    rintro ⟨y,sy,cy,e⟩
    rw [← (zpow_right_strictMono₀ (notch_gt N)).le_iff_le, ← e]
    exact b y sy.horiz.mem sy.light sy.rep.ne cy
  obtain ⟨j,hj⟩ := far_range s.horiz.mem s.rep.ne
  obtain ⟨i,⟨y,sy,cy,ey⟩,m⟩ := Int.exists_least_of_bdd ⟨low,bd⟩ ⟨j,x,s,cx,hj⟩
  obtain ⟨z,sz,cz,nz,ez⟩ := sy.clean cy
  refine ⟨z,B,sz,cz,nz,fun {u} su cu => ?_⟩
  obtain ⟨a,ea⟩ := far_range su.horiz.mem su.rep.ne
  rw [ez,ey,ea]
  exact (zpow_right_strictMono₀ (notch_gt N)).monotone (m a ⟨u,su,cu,ea⟩)

open HahnSeries

private def mass (a : Series) := mag a.orderTop

private lemma mass_pos (a) : 0 ≤ mass a := mag_nonneg _

private lemma mass_mul (a b) : mass (a*b) = mass a * mass b := by
  rw [mass,orderTop_mul,mag_add]; rfl

private lemma mass_pow (a) (n : ℕ) : mass (a^n) = mass a ^ n := by
  induction n with
  | zero => simp [mass,mag_zero]
  | succ n ih => rw [pow_succ,pow_succ,mass_mul,ih]

private lemma mass_C {c : ℂ} (hc : c ≠ 0) : mass (C c) = 1 := by
  rw [mass,C_apply,orderTop_single hc,WithTop.coe_zero,mag_zero]

private lemma mass_sub (a b) : mass (a-b) ≤ max (mass a) (mass b) := by
  unfold mass
  rw [← mag_strictAnti.antitone.map_min]
  exact mag_strictAnti.antitone min_orderTop_le_orderTop_sub

private lemma mass_ne {a} (h : 0 < mass a) : a ≠ 0 := by
  rintro rfl
  simp [mass,mag_top] at h

private lemma mass_order {a b} (ha : 0 < mass a) (h : mass a = mass b) :
    a.order = b.order := by
  have e := mag_strictAnti.injective h
  rwa [← order_eq_orderTop_of_ne_zero (mass_ne ha),
    ← order_eq_orderTop_of_ne_zero (mass_ne (ha.trans_eq h)), WithTop.coe_eq_coe] at e

private lemma mass_cancel {a b} (ha : 0 < mass a) (h : mass a = mass b) :
    ∃ c : ℂ, c ≠ 0 ∧ mass (a-C c*b) < mass a := by
  have an := leadingCoeff_eq_zero.not.mpr (mass_ne ha)
  have bn := leadingCoeff_eq_zero.not.mpr (mass_ne (ha.trans_eq h))
  let c := a.leadingCoeff / b.leadingCoeff
  have cn : c ≠ 0 := div_ne_zero an bn
  have m : mass a = mass (C c*b) := by rw [mass_mul,mass_C cn,one_mul,h]
  have e : a.leadingCoeff = (C c*b).leadingCoeff := by
    rw [leadingCoeff_mul]
    simp [c,bn]
  refine ⟨c,cn,lt_of_le_of_ne ((mass_sub _ _).trans (max_le le_rfl m.symm.le)) (fun t => ?_)⟩
  rw [leadingCoeff_eq,leadingCoeff_eq,← mass_order ha m] at e
  exact leadingCoeff_eq_zero.not.mpr (mass_ne (ha.trans_eq t.symm))
    (by rw [leadingCoeff_eq,← mass_order ha t.symm,coeff_sub,e,sub_self])

private def toneSeries (N : ℕ) [NeZero N] (F : ℍ → ℂ) : Series :=
  widen N (expansion N F)

private def burden (N : ℕ) [NeZero N] (F : ℍ → ℂ) : ℝ :=
  mass (toneSeries N F)

private lemma Lace.series_sub (h : Lace N F) (g : Lace N G) (c : ℂ) :
    toneSeries N (F - c • G) = toneSeries N F - C c * toneSeries N G := by
  have e : c • G = (fun _ => c) * G := rfl
  unfold toneSeries
  rw [e,(h.expands.has.sub ((HasExpansion.C c).mul g.expands.has)).eq,
    map_sub,map_mul,widen_C]

private lemma Lace.burden_sub (h : Lace N F) (g : Lace N G) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    burden N (F - c • G) ^ n ≤ max (burden N F ^ n) (burden N G ^ n) := by
  unfold burden
  have m := mass_sub (toneSeries N F) (C c * toneSeries N G)
  rw [← h.series_sub g c,mass_mul,mass_C hc,one_mul] at m
  refine (pow_le_pow_left₀ (mass_pos _) m n).trans ?_
  rcases max_choice (mass (toneSeries N F)) (mass (toneSeries N G)) with e|e
  · rw [e]; exact le_max_left ..
  · rw [e]; exact le_max_right ..

variable [Weighted]

private lemma Rooted.burden_pow {n} (r : Rooted N n x F) :
    burden N F ^ n = far x := by
  rw [far_def,r.lace.read r.horiz.mem r.light r.root,map_pow,burden,← mass_pow]; rfl

omit [NeZero N] [Weighted] in
private lemma Rooted.prop_eq {n} (r : Rooted N n x F) (t : Rooted N n y G)
    (hx : shine x = 1) (hy : shine y = 1) (c : ℂ) (e : F = c • G) : x = y := by
  have l := (Light.const (c^n)).mul t.light
  have he : x = constX (c^n) * y := by
    rw [← r.light.shape_face,← l.shape_face,
      (Light.const _).face_mul t.light,face_const,← r.root,← t.root,e]
    congr 1
    funext z
    exact mul_pow ..
  rw [he,map_mul,shine_const,hy,mul_one] at hx
  rw [he,hx,map_one,one_mul]

lemma Bottom.rigid [Germs] (hN : 3 ≤ N) (b : Bottom N k w x B)
    (s : Shield N k w y) (c : Cover y B) (hy : shine y = 1)
    (e : far x = far y) : x = y := by
  obtain ⟨F,r⟩ := b.toShield.root
  obtain ⟨G,t⟩ := s.root
  obtain ⟨f,pf,l,d⟩ := r.pattern
  have loop := d.loop r b.rep
  have d' := (t.tight s.rep pf loop).2
  have xp := far.pos b.rep.ne
  rw [← r.burden_pow] at xp e
  rw [← t.burden_pow] at e
  have hb : burden N F = burden N G :=
    (pow_left_inj₀ (mass_pos _) (mass_pos _) (pp_nz p k)).mp e
  have hp : 0 < burden N F := lt_of_not_ge fun h =>
    xp.ne' (by rw [h.antisymm (mass_pos _),zero_pow (pp_nz p k)])
  obtain ⟨z,zn,ez⟩ := mass_cancel hp hb
  apply r.prop_eq t b.clean hy z
  rw [← sub_eq_zero]
  by_contra hn
  obtain ⟨rep,q⟩ := (d.sub (d'.smul z)).growth_at l hN
    (r.lace.sub (t.lace.smul z)) hn loop
  have m := b.minimal (y := _) ⟨rep,q.horiz,q.light⟩ (by
    intro γ
    rw [← (q.rotate γ).burden_pow]
    have a := (r.rotate γ).lace.burden_sub (t.rotate γ).lace zn (p.val^k)
    rw [(r.rotate γ).burden_pow,(t.rotate γ).burden_pow] at a
    exact a.trans (max_le (b.cover γ) (c γ)))
  rw [← q.burden_pow,← r.burden_pow] at m
  rw [← r.lace.series_sub t.lace z] at ez
  exact (pow_lt_pow_left₀ ez (mass_pos _) (pp_nz p k)).not_ge m

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
