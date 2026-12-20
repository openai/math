module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Shine

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

lemma Glow.div {H : Subgroup (G p)} {c d : H → F p} {r s : QL p}
    (hr : Glow c r) (hs : Glow d s) : Glow (c-d) (r/s) := by
  refine ⟨div_ne_zero hr.1 hs.1, fun h => ?_⟩
  rw [map_div₀, hr.2, hs.2, Pi.sub_apply, μ_sub, mul_div_mul_comm]

lemma Glow.fixed {H : Subgroup (G p)} {r : QL p}
    (hr : Glow (0 : H → F p) r) (h : H) : h.val r = r := by
  rw [hr.2,Pi.zero_apply,μ_zero,one_mul]

namespace Loop
variable (L : Loop p)

def Carried (g : G p) (c d : L.H → F p) : Prop :=
  ∀ j h : L.H, h.val * g = g * j.val → d h = ω p g * c j

lemma carried_glow {c d : L.H → F p} {r : QL p} (hr : Glow c r)
    {g : G p} (hd : L.Carried g c d) : Glow d (g r) := by
  refine ⟨(map_ne_zero _).mpr hr.1, fun h => ?_⟩
  let j : L.H := ⟨g⁻¹ * h.val * (g⁻¹)⁻¹,
    Subgroup.Normal.conj_mem inferInstance _ h.property _⟩
  have he : h.val * g = g * j.val := by dsimp [j]; rw [inv_inv,mul_assoc g⁻¹,mul_inv_cancel_left]
  rw [← AlgEquiv.mul_apply,he,AlgEquiv.mul_apply,hr.2,map_mul,μ_act,hd j h he]

/-- Marks for one transition from condition P to Q. -/
structure Pin (P Q : (L.H → F p) → Prop)
    {K : Type} [AddCommGroup K] (action : G p → K → K) where
  mark : (L.H → F p) → K → Prop
  has {c} : P c → ∃ a, mark c a
  sub {c d a b} : mark c a → mark d b → mark (c-d) (a-b)
  zero {a} : mark 0 a → a = 0
  pass {c} : mark c 0 → Q c
  shift {g c d a} : mark c a → L.Carried g c d → mark d (action g a)

lemma Pin.unique {L : Loop p} {P Q} {K : Type} [AddCommGroup K] {action : G p → K → K}
    (π : L.Pin P Q action) {c a b} (ha : π.mark c a) (hb : π.mark c b) : a = b := by
  apply sub_eq_zero.mp
  apply π.zero
  simpa only [sub_self] using π.sub ha hb

def entry : L.Pin L.Start (L.Depth 1) (fun _ (a : F p) => a) where
  mark c a := ∃ r, Glow c r ∧ ∃ n : ℤ, ‖r‖ = ‖L.q‖ ^ n ∧ a = n
  has := by
    rintro c ⟨r,hr⟩
    have hf (g : L.H) : g.val (r ^ (p : ℕ)) = r ^ (p : ℕ) := by
      rw [map_pow,hr.2,mul_pow,μ_pow,one_mul]
    obtain ⟨n,hn⟩ := L.fixed_extract (pow_ne_zero _ hr.1) hf (norm_nonneg _) (norm_pow r p)
    exact ⟨n, r, hr, n, hn, rfl⟩

  sub := by
    rintro c d _ _ ⟨r,hr,n,hn,rfl⟩ ⟨s,hs,m,hm,rfl⟩
    exact ⟨_,hr.div hs,n-m,
      by rw [norm_div, hn, hm, zpow_sub₀ L.q_pos.ne'], (Int.cast_sub n m).symm⟩
  zero := by
    rintro _ ⟨r,hr,n,hn,rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n _).mpr (L.fixed_dvd hr.fixed hn)
  pass := by
    rintro c ⟨r,hr,n,hn,eq⟩
    obtain ⟨y,-,hy,hf⟩ := L.match_fixed
      ((ZMod.intCast_zmod_eq_zero_iff_dvd n _).mp eq.symm) hn
    exact L.deeper_of_close (n := 0) hr hf (by rw [pow_zero,one_mul]; exact hy)
  shift := by
    rintro g c d _ ⟨r,hr,n,hn,rfl⟩ hd
    exact ⟨_,L.carried_glow hr hd,n,by rw [norm_gloc,hn],rfl⟩

def blow (n : ℕ) (g : G p) (a : kL p) :=
  hue p g L.q ^ n * air p g a

def beam (n : ℕ) (r : QL p) := (r-1)/L.q^n

lemma beam_le {n : ℕ} {r} : ‖L.beam n r‖ ≤ 1 ↔ ‖r-1‖ ≤ ‖L.q‖ ^ n := by
  rw [beam,norm_div,norm_pow,div_le_one (pow_pos L.q_pos _)]

lemma beam_sub {n : ℕ} (hn : 0 < n) {r s}
    (hr : ‖L.beam n r‖ ≤ 1) (hs : ‖L.beam n s‖ ≤ 1) :
    ‖L.beam n (r/s)‖ ≤ 1 ∧
    small p (L.beam n r) - small p (L.beam n s) = small p (L.beam n (r/s)) := by
  have hd := L.shallow hn (L.beam_le.mp hs)
  have hu := near_unit hd
  have sn : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have sr : small p s = 1 := by
    rw [← small_one p, small_eq_iff p hu.le (norm_one (α := QL p)).le]
    exact hd
  have he : L.beam n r - L.beam n s = s * L.beam n (r/s) := by
    rw [beam,beam,beam, ← sub_div, ← mul_div_assoc, mul_sub, mul_div_cancel₀ _ sn,
      mul_one, sub_sub_sub_cancel_right]
  have hm : ‖L.beam n (r/s)‖ ≤ 1 := by
    rw [← one_mul ‖_‖, ← hu, ← norm_mul, ← he, hu, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hr (by rwa [norm_neg]))
  exact ⟨hm,by rw [← small_sub p hr hs, he, small_mul p hu.le hm,sr,one_mul]⟩

lemma beam_bound {n : ℕ} {r} :
    small p (L.beam n r) ≠ 0 ↔ ‖r-1‖ = ‖L.q‖ ^ n := by
  rw [small_ne_zero, beam, norm_div, norm_pow, div_eq_one_iff_eq (pow_pos L.q_pos n).ne']

lemma beam_blown {n : ℕ} {r} (hr : ‖L.beam n r‖ ≤ 1) (g : G p) :
    L.blow n g (small p (L.beam n r)) = small p (L.beam n (g r)) := by
  have hn := pow_ne_zero n L.q_ne
  have h0 : ‖g (L.q^n) / L.q^n‖ ≤ 1 := by
    rw [norm_div,norm_gloc,div_self (norm_ne_zero_iff.mpr hn)]
  rw [blow, ← hue_pow,hue,air_small, ← small_mul p h0 (by rwa [norm_gloc]),
    beam,beam,map_div₀,map_sub,map_one,div_mul_eq_mul_div,mul_div_cancel₀ _ ((map_ne_zero _).mpr hn)]

def exit {n : ℕ} (hn : ¬(p : ℕ) ∣ n) :
    L.Pin (L.Depth n) (L.Depth (n+1)) (L.blow n) where
  mark c a := ∃ r, Glow c r ∧ ‖L.beam n r‖ ≤ 1 ∧ a = small p (L.beam n r)
  has := by rintro c ⟨r,hr,h⟩; exact ⟨_,r,hr,L.beam_le.mpr h,rfl⟩
  sub := by
    rintro c d _ _ ⟨r,hr,h,rfl⟩ ⟨s,hs,k,rfl⟩
    exact ⟨_,hr.div hs,L.beam_sub (Nat.pos_of_ne_zero (level_ne_zero hn)) h k⟩

  zero := by
    rintro _ ⟨r,hr,-,rfl⟩
    by_contra ne
    have hf (g : L.H) : g.val (r-1) = r-1 := by rw [map_sub,map_one,hr.fixed]
    have hd := L.fixed_dvd (n := n) hf (by rw [zpow_natCast]; exact L.beam_bound.mp ne)
    exact hn (by exact_mod_cast hd)
  pass := by
    rintro c ⟨r,hr,h,eq⟩
    exact L.deeper hr ((L.beam_le.mp h).lt_of_ne (fun he => (L.beam_bound.mpr he) eq.symm))
  shift := by
    rintro g c d _ ⟨r,hr,h,rfl⟩ hd
    refine ⟨_,L.carried_glow hr hd, L.beam_le.mpr ?_, L.beam_blown h _⟩
    simpa only [map_sub,map_one] using
      ((norm_gloc g (r-1)).le.trans (L.beam_le.mp h))

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit
