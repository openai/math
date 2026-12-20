module
public import OAI.NumberTheory.RankCircuits.LT.Base.Fixed

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Flight
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (t : Flight K L)

section
variable {w w' : Spot L r} {v : Spot K r}

lemma under_deck (j : ℕ) (w : Spot L r) :
    w.under (t.deck j) = (Spot.under t.job)^[j] w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, deck_add, deck_one, Spot.under_comp]

lemma under_job_d (w : Spot L r) : (Spot.under t.job)^[t.d] w = w := by
  rw [← under_deck, deck_d, Spot.under_id]

lemma under_deck_i (j : ℕ) (w : Spot L r) :
    (w.under (t.deck j)).under t.i = w.under t.i := by
  rw [← Spot.under_comp, show (t.deck j).comp t.i = t.i by ext; simp]

lemma under_job_i (w : Spot L r) : (w.under t.job).under t.i = w.under t.i := by
  rw [← deck_one, under_deck_i]

lemma under_trans (e : w.under t.i = w'.under t.i) :
    ∃ j < t.d, w.under (t.deck j) = w' := by
  obtain ⟨b,rfl⟩ := Spot.of_surjective w
  obtain ⟨c,rfl⟩ := Spot.of_surjective w'
  rw [Spot.under_of, Spot.under_of] at e
  obtain ⟨g,hg⟩ := Spot.of_eq.mp e.symm
  rw [← Emb.smul_comp] at hg
  obtain ⟨j,hj,h⟩ := t.comp_trans hg.symm
  exact ⟨j,hj,by rw [Spot.under_of, h, Spot.of_smul]⟩

lemma split_iff (h : w.under t.i = v) :
    t.Split v ↔ w.under t.job ≠ w := by
  refine ⟨?_, fun h' => ⟨w,h,h'⟩⟩
  rintro ⟨w',h',hne⟩ hw
  obtain ⟨j,_,e⟩ := t.under_trans (h.trans h'.symm)
  apply hne
  rw [← e, under_deck, Function.IsFixedPt.iterate hw, hw]

lemma nonsplit_job (h : w.under t.i = v) (hs : ¬ t.Split v) : w.under t.job = w :=
  not_not.mp (mt (t.split_iff h).mpr hs)

lemma nonsplit_unique (h : w.under t.i = v) (hs : ¬ t.Split v)
    (h' : w'.under t.i = v) : w' = w := by
  obtain ⟨j,_,e⟩ := t.under_trans (h.trans h'.symm)
  rw [← e, under_deck, Function.IsFixedPt.iterate (t.nonsplit_job h hs)]

lemma split_period (h : w.under t.i = v) (hs : t.Split v) :
    Function.minimalPeriod (Spot.under t.job) w = t.d := by
  have : Fact t.d.Prime := ⟨t.prime⟩
  exact Function.minimalPeriod_eq_prime (t.under_job_d w) ((t.split_iff h).mp hs)

lemma split_inj (h : w.under t.i = v) (hs : t.Split v) :
    Set.InjOn (fun j => w.under (t.deck j)) (Finset.range t.d) := by
  rw [Finset.coe_range, ← t.split_period h hs]
  simp_rw [under_deck]
  exact Function.iterate_injOn_Iio_minimalPeriod

lemma split_card (hs : t.Split v) :
    (Finset.univ.filter (fun (w : Spot L r) => w.under t.i = v)).card = t.d := by
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  have : Finset.univ.filter (fun (w : Spot L r) => w.under t.i = v) =
      (Finset.range t.d).image (fun j => w.under (t.deck j)) := by
    ext y
    simp
    exact ⟨fun hy => t.under_trans (h.trans hy.symm), by rintro ⟨_,_,rfl⟩; rw [under_deck_i,h]⟩
  rw [this, Finset.card_image_iff.mpr (t.split_inj h hs), Finset.card_range]

variable (h : w.under t.i = v)

lemma split_norm (hs : t.Split v) (x : w.F) :
    Spot.map t.i h (t.NSpot h x) = x := by
  rw [NSpot, Spot.normMap_apply, Spot.map_read, show B.normMap r t.i = t.NB r from rfl,
    i_NB, map_prod, Finset.prod_eq_single 0]
  · simp
  · intro j hj hj0
    have hw : w.under (t.deck j) ≠ w := fun e => hj0 (t.split_inj h hs hj
      (Finset.mem_range.mpr t.prime.pos) (by dsimp; rw [e, deck_zero, Spot.under_id]))
    rw [← deckB, ← Spot.map_read _ rfl, Spot.read_post_of_ne hw, map_one]
  · exact fun h => (h (Finset.mem_range.mpr t.prime.pos)).elim

lemma split_map_surjective (hs : t.Split v) : Function.Surjective (Spot.map t.i h) :=
  fun x => ⟨_, t.split_norm h hs x⟩

def splitEquiv (hs : t.Split v) : v.F ≃+* w.F :=
  RingEquiv.ofBijective _ ⟨(Spot.map t.i h).injective, t.split_map_surjective h hs⟩

lemma splitEquiv_apply (hs : t.Split v) (x : v.F) :
    t.splitEquiv h hs x = Spot.map t.i h x := by rfl

lemma splitEquiv_symm (hs : t.Split v) (x : w.F) :
    (t.splitEquiv h hs).symm x = t.NSpot h x :=
  (t.splitEquiv h hs).injective (by rw [RingEquiv.apply_symm_apply, splitEquiv_apply, t.split_norm h hs])

section
variable (hs : ¬ t.Split v)

abbrev localJob := Spot.map t.job (t.nonsplit_job h hs)

include hs

lemma nonsplit_map_post (x : v.F) :
    B.map r t.i (v.post x) = w.post (Spot.map t.i h x) := by
  refine B.ext_spot fun w' => ?_
  by_cases hw : w' = w
  · subst w'; rw [← Spot.map_read _ h, Spot.read_post, Spot.read_post]
  · rw [← Spot.map_read _ rfl, Spot.read_post_of_ne hw,
      Spot.read_post_of_ne (mt (t.nonsplit_unique h hs) hw), map_one]

lemma localJob_read (x : B L r) :
    t.localJob h hs (w.read x) = w.read (B.map r t.job x) :=
  Spot.map_read ..

lemma localJob_iterate_read (j : ℕ) (x : B L r) :
    (t.localJob h hs)^[j] (w.read x) = w.read ((B.map r t.job)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, localJob_read]

lemma localJob_d (x : w.F) : (t.localJob h hs)^[t.d] x = x := by
  obtain ⟨x,rfl⟩ := w.read_surjective x
  rw [localJob_iterate_read, jobB_d]

lemma localJob_i (x : v.F) : t.localJob h hs (Spot.map t.i h x) = Spot.map t.i h x := by
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [Spot.map_read, localJob_read, jobB_i]

lemma localJob_post (x : w.F) :
    B.map r t.job (w.post x) = w.post (t.localJob h hs x) := by
  refine B.ext_spot fun w' => ?_
  by_cases hw : w' = w
  · subst w'; rw [← t.localJob_read h hs, Spot.read_post, Spot.read_post]
  · have e : w'.under t.job ≠ w := fun e => hw (t.nonsplit_unique h hs
      (by rw [← under_job_i, e, h]))
    rw [← Spot.map_read _ rfl, Spot.read_post_of_ne hw, Spot.read_post_of_ne e, map_one]

lemma localJob_fixed (x : w.F) :
    t.localJob h hs x = x ↔ ∃ y, Spot.map t.i h y = x := by
  refine ⟨fun hx => ?_, by rintro ⟨_,rfl⟩; exact localJob_i ..⟩
  obtain ⟨y,hy⟩ := (t.fixedB (w.post x)).mp (by rw [t.localJob_post h hs, hx])
  exact ⟨v.read y, by rw [Spot.map_read, hy, Spot.read_post]⟩

lemma read_NB (x : B L r) :
    Spot.map t.i h (v.read (t.NB r x)) =
      ∏ j ∈ Finset.range t.d, (t.localJob h hs)^[j] (w.read x) := by
  rw [Spot.map_read, i_NB, map_prod]
  simp_rw [localJob_iterate_read]

lemma nonsplit_norm (x : w.F) :
    Spot.map t.i h (t.NSpot h x) = ∏ j ∈ Finset.range t.d, (t.localJob h hs)^[j] x := by
  rw [NSpot, Spot.normMap_apply]
  simpa only [Spot.read_post] using t.read_NB h hs (w.post x)

lemma nonsplit_read (x : B L r) :
    v.read (t.NB r x) = t.NSpot h (w.read x) := by
  apply (Spot.map t.i h).injective
  rw [t.read_NB h hs, t.nonsplit_norm h hs]

lemma nonsplit_norm_job (x : w.F) : t.NSpot h (t.localJob h hs x) = t.NSpot h x := by
  obtain ⟨x,rfl⟩ := w.read_surjective x
  rw [localJob_read, ← t.nonsplit_read h hs, ← t.nonsplit_read h hs, NB_job]
end

lemma NSpot_map (x : v.F) : t.NSpot h (Spot.map t.i h x) = x ^ t.stretch v := by
  unfold stretch
  split
  · rename_i hs
    rw [pow_one]
    apply (Spot.map t.i h).injective
    rw [t.split_norm h hs]
  · rename_i hs
    obtain ⟨x,rfl⟩ := v.read_surjective x
    rw [Spot.map_read, ← t.nonsplit_read h hs, NB_i, map_pow]

include h in
lemma deg : w.deg = v.deg * t.stretch v := by
  obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm v.F
  have hm : v.mass (t.NSpot h (Spot.map t.i h x)) = _ := Spot.normMap_mass _ _ _
  rw [NSpot_map, Spot.mass, Spot.mass, norm_pow, ← pow_mul, Spot.map_norm, mul_comm] at hm
  exact (pow_right_strictMono₀ hx).injective hm.symm

lemma norm_NSpot (x : w.F) : ‖t.NSpot h x‖ = ‖x‖ ^ t.stretch v := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) (Nat.ne_of_gt v.deg_pos),
    ← pow_mul, mul_comm, ← t.deg h]
  exact Spot.normMap_mass _ _ _

section
variable (hs : ¬ t.Split v)

def localσ : w.F ≃+* w.F :=
  RingEquiv.ofBijective (t.localJob h hs) ⟨(t.localJob h hs).injective,
    fun x => ⟨(t.localJob h hs)^[t.d.pred] x, by
      rw [← Function.iterate_succ_apply' (t.localJob h hs), Nat.succ_pred_eq_of_pos t.prime.pos, localJob_d]⟩⟩

lemma localσ_apply (x : w.F) : t.localσ h hs x = t.localJob h hs x := by rfl

lemma localσ_order : orderOf (t.localσ h hs) = t.d := by
  have hp (n : ℕ) (x : w.F) : (t.localσ h hs ^ n) x = (t.localJob h hs)^[n] x := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, pow_succ']
      rfl
  have : Fact t.d.Prime := ⟨t.prime⟩
  refine orderOf_eq_prime (RingEquiv.ext fun x => by rw [hp, localJob_d]; rfl) ?_
  intro he
  have h1 : t.σ = 1 := RingEquiv.ext fun x => w.diag.injective (by
    rw [show w.diag (t.σ x) = t.localσ h hs (w.diag x) from
      (Spot.map_diag t.job (t.nonsplit_job h hs) x).symm, he]
    rfl)
  exact t.prime.ne_one (t.order.symm.trans (by simp [h1]))

end

end

variable {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)} (h : w.under t.i = v)

lemma NSpotU_pi : t.NSpotU h w.pi = v.pi ^ t.stretch v := by
  ext
  change t.NSpot h (w.pi : w.F) = _
  simpa using t.NSpot_map h (v.pi : v.F)

include h in
lemma NAU_P : t.NAU w.P = v.P ^ t.stretch v := by
  rw [Spot.P, Spot.P, ← map_pow, ← t.NSpotU_pi h]
  exact Units.ext (Ade.normMap_spot _ h (w.pi : w.F))
