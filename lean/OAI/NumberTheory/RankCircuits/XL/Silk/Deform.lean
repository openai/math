module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Vertical
public import OAI.NumberTheory.RankCircuits.XL.Silk.Newton

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}
variable {L : Type*} [Field L]
variable {G D : Span L} {ρ : F → L} {b : L} {W : Span F} {k : ℕ}

namespace Vertical
variable (v : Vertical R t ρ G)
include v
local notation "V" => tip R t
local notation "μ" => mistIdeal R t

section
variable (h : Lace R n W f) (nz : ρ f ≠ 0)
include h nz

lemma le_tip : W ≤ V := by
  silk only [v.unit (v.le h.mem) nz,h.mem_colon,v.point,v.le]

lemma strict : (R / W) ⊓ (R * ⌜t⌝) ≤ (R / W) * ⌜t⌝ := by
  silk only [v.le_tip h nz,v.inf,v.point,v.le,t⁻¹,v.ne]

lemma flash (d : PrimeAt G D)
    (hx : x ∈ R / W)
    (hb : b ∈ G) (nb : b ∉ D)
    (cover : ⌜b⌝ * send ρ (R / W) ≤ G * ⌜ρ x⌝) :
    ρ (x ^ n / f) ∉ D := by
  let P := pull R ρ D
  have p : PrimeAt R P := v.base.prime_pull d v.range.le
  obtain ⟨y,hy,rfl⟩ := v.lift hb
  have g : y ∉ P := fun e => nb (v.base.mem_pull.mp e).2
  have tp : t ∈ P := v.base.mem_pull.mpr
    ⟨v.t_mem, by rw [(v.map_zero v.t_mem).mpr (by silk only [v.box])]; exact zero_mem _⟩
  let J := R / W
  have j := h.pocket
  have xr := j.le hx
  have xrj : R * ⌜x⌝ ≤ J := by silk (F := F)
  have z : ⌜y⌝ * J ≤ R * ⌜x⌝ + R * ⌜t⌝ := by
    rw [← v.kernel, ← v.base.pull_send (xrj.trans j.le), v.base.le_pull,
      v.base.send_mul (atom_le.mpr hy) j.le,
      v.base.send_mul le_rfl (atom_le.mpr xr),
      v.base.send_atom hy,v.base.send_atom xr,v.range]
    exact ⟨by silk (F := F),cover⟩
  have z' := Span.slide J z (by silk (F := F)) xrj
  have e : ⌜y⌝ * J ≤ ⌜x⌝ * R + P * J := by
    silk (F := F) [v.strict h nz]
  exact fun mem => h.detect_mod p v.noeth hy g e (v.base.mem_pull.mpr ⟨h.pay hx,mem⟩)

lemma avoid {s : Finset (Span L)} (hs : ∀ D ∈ s, Bond G D) :
    ∃ x ∈ R / W, ∀ D ∈ s, ρ (x ^ n / f) ∉ D := by
  have p := v.range ▸ v.base.pocket_send h.pocket
  have ne := mem_send ρ h.mem_colon
  obtain ⟨a,ha,c⟩ := v.sealed.pick p (by silk only [ne,nz]) hs
  obtain ⟨x,hx,rfl⟩ := (v.base.send_mem h.pocket.le).mp ha
  refine ⟨x,hx,fun D d => ?_⟩
  obtain ⟨b,hb,nb,w⟩ := c D d
  exact v.flash h nz (hs D d).prime hx hb nb w

omit nz in
lemma pay_eq (hx : x ∈ R / W) :
    ρ x ^ n = ρ f * ρ (x ^ n / f) := by
  rw [← v.base.pow (h.pocket.le hx), ← v.base.mul h.mem (h.pay hx),
    mul_div_cancel₀ _ h.ne]

theorem cutPower : CutPower G n (ρ f) := by
  intro s hs
  obtain ⟨x,hx,c⟩ := v.avoid h nz hs
  exact ⟨ρ x,v.map (h.pocket.le hx),_,v.map (h.pay hx),v.pay_eq h hx,c⟩

end

/-- A module with n-integral products on the thickening and
dense residues already lies in the thickening. -/
lemma thick_module (hn : 0 < n) (unit : UnitAt R (n:F)) (hk : 1 ≤ k)
    (le : M ≤ V) (s : M ^ n ≤ R + μ ^ k)
    (dense : ∀ D, Bond G D → ∃ x ∈ M, ρ x ∉ D) :
    M ≤ R + μ ^ k := by
  have p := v.point
  have r := v.box
  have l := v.le
  induction k,hk using Nat.le_induction with
  | base =>
    rw [pow_one] at s ⊢
    intro x hx
    have w := (v.regular (p.box.pow_mem (le hx) n)).mpr (by silk (F := F))
    rw [v.chart.pow (le hx)] at w
    exact (v.regular (le hx)).mp (v.sealed.cancel_pow hn (v.residue_frac (le hx)) w)
  | succ k hk ih =>
    let B := R + μ ^ (k+1)
    have b : Box B := by silk (F := F)
    have q : Pocket V (μ ^ k) := by silk (F := F)
    specialize ih (by silk (F := F))
    intro y hy
    refine v.thick_test (Nat.succ_pos _) (le hy) ?_
    intro D d
    obtain ⟨x,hx,g⟩ := dense D d
    have reg := (v.regular (le hx)).mpr (by silk (F := F))
    have extra : x ^ (n+1) ∈ B := q.next_power b
      (by silk (F := F)) (by silk (F := F)) (le hx) (by silk (F := F)) (by silk (F := F))
    refine ⟨x ^ (n+n), by silk (F := F), ?_,?_⟩
    · rw [v.chart.pow (le hx)]
      exact d.prime.outside_pow reg g _
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [show a.succ+a.succ = a+(a.succ+1) by omega,pow_add x,← mul_assoc]
      silk (F := F)

lemma thick_clear (h : Lace R n W f) (nz : ρ f ≠ 0) (unit : UnitAt R (n:F))
    (hk : 1 ≤ k) (ux : UnitAt V x) (e : x ^ n - f ∈ μ ^ k) :
    x ∈ (R + μ ^ k) / W := by
  have p := v.point
  have r := v.box
  have l := v.le
  have j := h.pocket
  let M := (R / W) * ⌜x⁻¹⌝
  have le : M ≤ V := by silk (F := F)
  have s : M ^ n ≤ R + μ ^ k := by
    unfold M
    rw [mul_pow]
    silk (F := F) [h.pow_le,inv_pow x n]
  have dense (D) (d : Bond G D) : ∃ z ∈ M, ρ z ∉ D := by
    obtain ⟨a,ha,c⟩ := v.avoid h nz (s := {D}) (by simpa)
    specialize c D (by simp)
    refine ⟨a * x⁻¹,by silk (F := F),?_⟩
    rw [v.chart.mul (l (j.le ha)) ux.inv_mem, v.chart.inv ux]
    have w : ρ x ^ n = ρ f := by
      rw [← v.chart.pow ux.mem, v.residue_eq (p.box.pow_mem ux.mem n) (l h.mem)]
      silk (F := F)
    silk only [d.prime,c,nz,w,v.pay_eq h ha,h.pos,mul_pow (ρ a) (ρ x)⁻¹ n,
      inv_pow (ρ x) n]
  have w := v.thick_module h.pos unit hk le s dense
  rw [Span.mem_div]
  intro y hy
  refine v.thick_test hk (p.box.mul_mem ux.mem (v.le_tip h nz hy)) ?_
  intro D d
  obtain ⟨z,hz,g⟩ := dense D d
  exact ⟨z,w hz,g, by silk (F := F)⟩

/-- If the residue is a power, the defect misses the entire special fiber. -/
theorem dart_one (h : Lace R n (1 + ⌜x⌝) f) (nz : ρ f ≠ 0) (unit : UnitAt R (n:F))
    (hb : b ∈ G) (e : b ^ n = ρ f) :
    1 ≤ dart R n (1 + ⌜x⌝) f + R * ⌜t⌝ := by
  have xv : x ∈ V := by silk only [v.le_tip h nz]
  obtain ⟨k,hk,matchK⟩ := v.match_pair xv
  have p := v.point
  have l := v.le
  obtain ⟨y,hy,rfl⟩ := v.lift hb
  have u := v.unit (l hy) (by silk (F := L) only [e,nz,h.pos])
  have d : y ^ n - f ∈ μ := by
    rw [← v.residue_eq (p.box.pow_mem u.mem n) (l h.mem), v.base.pow hy,e]
  obtain ⟨z,uz,err,ez⟩ := p.approx_pow (by silk only [unit,l]) u d hk
  obtain ⟨a,ha,da⟩ := Span.mem_add_iff.mp
    (matchK (v.thick_clear h nz unit hk uz ez))
  have eq := (v.residue_eq (l hy) (l (h.pocket.le ha))).mpr (by silk only [err,da])
  have one : ρ (a ^ n / f) = 1 := mul_left_cancel₀ nz (by rw [
    ← v.pay_eq h ha, ← eq,e,mul_one])
  refine Span.one_le.mpr (Span.mem_add_iff.mpr ⟨_,Lace.mem_dart ha,?_⟩)
  rw [← v.map_zero (sub_mem v.box.one_mem (h.pay ha)),
    v.base.sub v.box.one_mem (h.pay ha),v.base.one,one,sub_self]

end Vertical

end OAI.NumberTheory.RankCircuits.XL.Silk
