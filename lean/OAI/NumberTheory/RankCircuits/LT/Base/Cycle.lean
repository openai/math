module
public import OAI.NumberTheory.RankCircuits.LT.Base.Good
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift
public import OAI.NumberTheory.RankCircuits.XL.North.Current

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}


private lemma frob_close {x : QL p} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(frob p ^ n) x - x ^ p.val ^ n‖ < 1 := by
  rw [← small_eq_iff p (by rw [norm_gloc]; exact hx)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx), small_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, small_frob, ih, pow_succ, pow_mul]

namespace Good
variable (h : Good K p)
include h

lemma frob_power (g : GLoc p) : ∃ n : ℕ, ∀ a : Emb K, loc p (frob p) ^ n • a = loc p g • a := by
  let φ := (MulAction.toPermHom GQ (Emb K)).comp (loc p)
  let H := (Subgroup.zpowers (φ (frob p))).comap φ
  have hc : IsClosed (H : Set (GLoc p)) := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
    filter_upwards [eventually_all.mpr fun a : Emb K =>
      ((continuous_loc p).tendsto x).eventually (a.eventually_smul _)] with y hy
    change φ y ∉ Subgroup.zpowers _
    rw [show φ y = φ x from Equiv.ext hy]
    exact hx
  have hi : inertia p ≤ H := by
    intro x hx
    change φ x ∈ Subgroup.zpowers _
    rw [show φ x = 1 from Equiv.ext (h.fixed x hx)]
    exact one_mem _
  have hg : g ∈ H := by rw [(froben_frob p).generates H hc hi (Subgroup.mem_zpowers _)]; trivial
  obtain ⟨n,he⟩ := mem_powers_iff_mem_zpowers.mpr
    (show φ g ∈ Subgroup.zpowers (φ (frob p)) from hg)
  refine ⟨n,fun a => ?_⟩
  rw [← map_pow]
  change φ ((frob p)^n) a = φ g a
  rw [map_pow]
  exact DFunLike.congr_fun he a

lemma same {a b : Emb K} :
    Spot.of (some p) a = Spot.of (some p) b ↔ ∃ n : ℕ, loc p (frob p) ^ n • a = b := by
  rw [Spot.of_eq]
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨n,e⟩ := h.frob_power g
    exact ⟨n,e a⟩
  · rintro ⟨n,rfl⟩
    exact ⟨frob p ^ n, by rw [map_pow]; rfl⟩

lemma period (a : Emb K) : MulAction.period (loc p (frob p)) a = (Spot.of (some p) a).deg := by
  let f := loc p (frob p)
  have hpos : 0 < MulAction.period f a :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (Function.Injective.mem_periodicPts (MulAction.injective f) a)
  have e : (Spot.of (some p) a).fiber =
      (Finset.range (MulAction.period f a)).image (fun n => f ^ n • a) := by
    ext b
    rw [Spot.mem_fiber, eq_comm, h.same, Finset.mem_image]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_, Finset.mem_range.mpr (Nat.mod_lt n hpos), MulAction.pow_mod_period_smul _⟩
    · rintro ⟨n,_,he⟩; exact ⟨n,he⟩
  rw [Spot.deg, e, Finset.card_image_iff.mpr _, Finset.card_range]
  simpa [smul_iterate, MulAction.period_eq_minimalPeriod] using Function.iterate_injOn_Iio_minimalPeriod (f:=fun a => f • a) (x:=a)

lemma fix_iff (a : Emb K) (m : ℕ) :
    loc p (frob p) ^ m • a = a ↔ (Spot.of (some p) a).deg ∣ m := by
  rw [MulAction.pow_smul_eq_iff_period_dvd, h.period]

lemma fix_deg (a : Emb K) : loc p (frob p) ^ (Spot.of (some p) a).deg • a = a :=
  (h.fix_iff _ _).mpr dvd_rfl

lemma pow_size {v : Spot K (some p)} {x : v.F} (hx : ‖x‖ ≤ 1) : ‖x - x ^ v.size‖ < 1 := by
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [← v.norm_embed, map_sub, map_pow, v.embed_read]
  have hx' : ‖x v.rep‖ ≤ 1 := by rwa [← v.embed_read, v.norm_embed]
  have he : airLoc (some p) (frob p ^ v.deg) • v.rep = v.rep := by
    rw [airLoc_some, map_pow, h.fix_iff, Spot.of_rep]
  have := frob_close hx' v.deg
  rwa [← x.equiv, he] at this

end Good

namespace Flight

variable (t : Flight K L) (good : Good L p) {v : Spot K (some p)} {w : Spot L (some p)}
include good

lemma split_iff_fix (b : Emb L) (h : Spot.of (some p) (b.comp t.i) = v) :
    t.Split v ↔ loc p (frob p) ^ v.deg • b = b := by
  rw [good.fix_iff, t.deg (v:=v) (by rwa [Spot.under_of]), stretch]
  split
  · simpa
  · rename_i hs
    simp only [hs, false_iff]
    exact Nat.not_dvd_of_pos_of_lt v.deg_pos (lt_mul_of_one_lt_right v.deg_pos t.prime.one_lt)

lemma fix_comp (b : Emb L) (h : Spot.of (some p) (b.comp t.i) = v) :
    ∃ j < t.d, b.comp (t.deck j) = loc p (frob p) ^ v.deg • b := by
  apply t.comp_trans
  rw [Emb.smul_comp, ← h]
  exact ((good.under t.i).fix_deg _).symm

lemma nonsplit_frob (h : w.under t.i = v) (hs : ¬ t.Split v) :
    ∃ j < t.d, 0 < j ∧ ∀ x : w.F, ‖x‖ ≤ 1 →
      ‖(t.localJob h hs)^[j] x - x ^ v.size‖ < 1 := by
  have hh : Spot.of (some p) (w.rep.comp t.i) = v := by rw [← Spot.under_of, Spot.of_rep, h]
  obtain ⟨j,hj,e⟩ := t.fix_comp good w.rep hh
  refine ⟨j,hj,Nat.pos_of_ne_zero ?_,fun x hx => ?_⟩
  · rintro rfl
    rw [deck_zero] at e
    exact hs ((t.split_iff_fix good _ hh).mpr e.symm)
  · obtain ⟨x,rfl⟩ := w.read_surjective x
    rw [localJob_iterate_read, ← deckB, ← w.norm_embed, map_sub, map_pow, w.embed_read,
      w.embed_read, B.map_apply, e, ← map_pow, ← airLoc_some, x.equiv]
    exact frob_close (by rwa [← w.embed_read, w.norm_embed]) _
