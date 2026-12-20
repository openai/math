module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Still
public import OAI.NumberTheory.RankCircuits.XL.Gal.Winds
public import OAI.NumberTheory.RankCircuits.XL.Gal.Inertia

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

variable {p q : Nat.Primes} {r : LRes p q} {b : Gauge r}

lemma fix_ur (hur : r.Ur) {x : sl p}
    (hx : r.rho (frob q) * x.val = x.val * r.rho (frob q)) :
    x ∈ r.fixSl := by
  rw [← r.swing_ker, LinearMap.mem_ker]
  have hi g (hg : g ∈ inertia q) : r.swing x g = 0 := by
    rw [r.swing_def, r.motion_apply, hur g hg, mul_one, one_mul, sub_self]
  exact jet_ext (r.swing_jet x) r.tangent.zero_mem
    (fun g hg => hi g (wild_le_inertia q hg)) (hi _ (tau_mem q))
    (by rw [r.swing_def, r.motion_apply, hx, sub_self]; rfl)

lemma h0_regular (hp : (2 : ZMod p) ≠ 0) (hur : r.Ur)
    (hn : ¬Scalar (r.rho (frob q))) : 0 < r.h0 := by
  let x : sl p := ⟨_, trace_cut hp (r.rho (frob q))⟩
  let y : r.fixSl := ⟨x, fix_ur hur (commute_cut _)⟩
  have : Nontrivial r.fixSl :=
    ⟨y, 0, fun he => cut_ne hn (congrArg (fun z => z.val.val) he)⟩
  exact Module.finrank_pos (R := ZMod p) (M := r.fixSl)

lemma h0_scalar (hur : r.Ur) (hs : Scalar (r.rho (frob q))) : r.h0 = 3 := by
  obtain ⟨c,hc⟩ := hs
  have : r.fixSl = ⊤ := top_unique (fun x _ => fix_ur hur (by rw [hc]; simp))
  rw [Resid.h0, this, finrank_top, finrank_sl]

lemma kill_detect {K : Type*} [Field K] {A : Mat K} (h : A ≠ 0) :
    ∃ i j : Fin 2, ∀ D : Mat K, A * D = 0 → D.trace = 0 → D i j = 0 → D = 0 := by
  obtain ⟨r,j,hj⟩ : ∃ r j, A r j ≠ 0 := by
    by_contra! hh
    exact h (Matrix.ext hh)
  obtain ⟨i,pair⟩ : ∃ i : Fin 2, (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) := by
    rcases (show j = 0 ∨ j = 1 by omega) with e|e
    · exact ⟨1,.inl ⟨e,rfl⟩⟩
    · exact ⟨0,.inr ⟨e,rfl⟩⟩
  refine ⟨i,j,fun D kill ht hi => ?_⟩
  have step (k) (hk : D i k = 0) : D j k = 0 := by
    have e : (A * D) r k = 0 := by rw [kill]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at e
    apply (mul_eq_zero.mp (show A r j * D j k = 0 from ?_)).resolve_left hj
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [hk] using e
  have hd : D i i = 0 := by
    rw [Matrix.trace_fin_two] at ht
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [step _ hi] using ht
  ext k l
  have hl : D i l = 0 := by rcases (show l = i ∨ l = j by omega) with e|e <;> rwa [e]
  rcases (show k = i ∨ k = j by omega) with e|e <;> rw [e]
  · exact hl
  · exact step _ hl

lemma tap_wild (L : LodeLaw r) (hur : r.Ur) {ι : Type} {z : ι → Lifting r}
    (T : Tap (pool z)) (g) (hg : g ∈ wild q) : T.jet g = 0 :=
  (T.jet_tick g).match_d T.mat_one (fun _ =>
    (L.wild_iff _ hg).mpr (hur g (wild_le_inertia q hg)))

variable {s : ℤˣ}

lemma tap_column (L : LodeLaw r) (hur : r.Ur) {ι : Type} {z : ι → Lifting r}
    (T : Tap (pool z)) (hz : ∀ i, (z i).StSign s) :
    (r.rho (frob q) - (((s : ℤ) : ZMod p) * q.val) • 1) * T.jet (tau q) = 0 := by
  have n := (T.jet_tick (tau q)).sub T.mat_one
  rw [hur _ (tau_mem q), sub_self, sub_zero] at n
  have u := T.ink_tick (((s : ℤ) : ℤ_[p]) * q.val)
  simp only [map_mul, map_intCast, map_natCast] at u
  have h := ((T.jet_tick (frob q)).mul n).match_d (n.smul u)
    (fun i => L.st_column _ (hz i))
  rw [mul_zero, zero_smul, zero_add, zero_add] at h
  rw [sub_mul, h, smul_mul_assoc, one_mul, sub_self]

theorem st_regular (L : LodeLaw r) (hne : q ≠ p) (hp : (2 : ZMod p) ≠ 0)
    (hb : b.Sharp) (hur : r.Ur) (hn : ¬Scalar (r.rho (frob q))) :
    Nonempty (Chart b {V | V.StSign s}) := by
  obtain ⟨i,j,detect⟩ := kill_detect
    (show (r.rho (frob q) - (((s : ℤ) : ZMod p) * q.val) • 1) ≠ 0 from
      fun e => hn ⟨_, sub_eq_zero.mp e⟩)
  have bound : Thin p r.h0 (ZMod p) :=
    ⟨inferInstance, by
      rw [Thin.card_p]
      simpa using Nat.pow_le_pow_right p.2.pos (show 1 ≤ r.h0 from h0_regular hp hur hn)⟩
  let c : Set (Lifting r) := {V | V.StSign s}
  apply b.chart_smooth c
  rw [ite_eq_right hne, add_zero]
  apply bound.inj (fun d => d.val (tau q) i j)
  suffices ∀ d ∈ b.spray c, d (tau q) i j = 0 → d = 0 from
    fun x y h => Subtype.ext (sub_eq_zero.mp
      (this _ (sub_mem x.property y.property) (sub_eq_zero.mpr h)))
  intro d hd hij
  apply hb c d hd
  obtain ⟨_,_,z,hz,T,rfl⟩ := b.mem_spray.mp hd
  have hs (k) := (b.slice_stSign _ s).mpr (hz k)
  have ht : T.jet (tau q) = 0 :=
    detect _ (tap_column L hur T hs) (by
      simpa [hur _ (inv_mem (tau_mem q))] using T.isJet.det (tau q)) hij
  have tr : (T.jet (frob q)).trace = 0 :=
    (T.jet_trace _).match_d (T.ink_tick (((s : ℤ) : ℤ_[p]) * (q.val+1)))
      (fun k => by rw [map_mul, map_intCast, map_add, map_natCast, map_one]; exact (hs k).2)
  obtain ⟨x,hx⟩ := regular hp T.isJet hn tr
  have hi g (hg : g ∈ inertia q) : r.swing x g = 0 := by
    rw [r.swing_def, r.motion_apply, hur g hg, mul_one, one_mul, sub_self]
  exact ⟨x, jet_ext (r.swing_jet x) T.isJet
    (fun g hg => by rw [hi g (wild_le_inertia q hg), tap_wild L hur T g hg])
    (by rw [hi _ (tau_mem q), ht]) hx⟩

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
