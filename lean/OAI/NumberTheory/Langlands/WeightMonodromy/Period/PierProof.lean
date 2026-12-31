module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Compass
public import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Rig.RigSizes
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Rig.RigChecks
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Sheet
import OAI.NumberTheory.Langlands.FinPlace.SparseContact

/-!
# Pier construction

Mesh and width selection for sparse period arithmetic.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Sparse Real Sight Incidence

namespace Rig

open ArithmeticGeometry.Langlands Langlands

variable {c : Challenge} (r : Rig c) (t : ℕ)

/-- Good label selection (also for translated meshes). -/
private structure Good (S : Finset (r.K t).G) : Prop where
  regular : (r.v t).phaseData.Regular S r.f (r.k t)
  contact : (r.v t).phaseData.ContactLE S (r.fee t)
  density : (S.card : ℝ) / (r.K t).d = 1 / r.base.d / (r.A t)^10

variable {r t} {S : Finset (r.K t).G}

private theorem Good.translate (h : Good r t S) {d} (hd : d ∈ (r.v t).decomp ℚ) :
    Good r t (S.leftMul d) :=
  ⟨FinPlace.regular_leftMul hd h.regular, FinPlace.contactLE_leftMul hd h.contact,
   by rw [Finset.card_leftMul, h.density]⟩

private theorem Good.card_eq (h : Good r t S) {S'} (h' : Good r t S') : S.card = S'.card :=
  Nat.cast_injective (R := ℝ) (div_left_inj' (Nat.cast_ne_zero.mpr (r.K t).d_pos.ne')
    |>.mp (h.density.trans h'.density.symm))

private theorem Good.sheet (h : Good r t S) (y) :
    (launch S r.span y r.cells).Sheet (r.v t).phaseData r.f (r.k t) := by
  have he : (r.v t).phaseData.L = log c.P.p := by
    change logPrime (r.v t).p = _
    simp [v,logPrime]
  exact sheet_launch _ _ _ _ h.regular (he.symm ▸ log_pos (one_lt_two.trans_le (prime c)))
    (by rw [he]; rfl) (r.fine.trans (by norm_num)) r.cells_pos

private theorem Good.order (h : Good r t S) (y) :
    (launch S r.span y r.cells).highOrd (r.H t) = (r.A t)^11 := by
  rw [Side.highOrd, Side.horiz, span_launch, Side.density, GField.card_G]
  change r.H t / (r.span * ((S.card:ℝ) / (r.K t).d)) = _
  rw [h.density, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  change (r.A t * r.rate) / (r.rate / _) = _
  rw [div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ r.rate_pos.ne']
  exact (pow_succ' _ _).symm

private theorem Good.fits (h : Good r t S) (hr : r.Ready t) {j} (hj : j ≤ c.J t) :
    Sparse.Fits (T t) (r.H t) (exp (T t)) (launch S r.span (r.y t j) r.cells) where
  lo := by
    have hy : r.y t j ≤ r.y t (c.J t) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (log_pos (res c)).le)
    change -T t ≤ -r.y t j - r.span
    linarith only [hy, hr.shift]
  hi := neg_nonpos.mpr ((r.start_nonneg t).trans (r.start_le t _))
  ord_min := by rw [h.order]; exact one_le_pow₀ (r.A_one t)
  ord_max := by rw [h.order]; exact hr.order
  deep := by
    rw [h.order]
    change _ ≤ exp (- - r.y t j)
    rw [neg_neg]
    exact hr.deep j
  fine := fine_launch _ _ _ _ r.fine
  count := by rw [Nat.card_fin]; exact hr.cells.trans hr.size.M_min

private theorem Ready.exists_good [LocalContactSum] (hr : r.Ready t) (a : r.base.G) :
    ∃ S : Finset (r.K t).G, Good r t S ∧ ∀ g ∈ S, GField.res (r.le t) g = a := by
  let w := r.v t
  let e := w.relE (r.le t)
  have hep : 0 < e := w.relE_pos (r.le t)
  have hk : r.k t * r.amp t ^ 10 = e := Nat.div_mul_cancel hr.dvd
  have hkp : 0 < r.k t := Nat.pos_of_ne_zero (fun h => hep.ne (by rw [← hk, h, zero_mul]))
  have hk' : (r.k t : ℝ) / e = 1 / (r.A t)^10 := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hep.ne') (pow_ne_zero _ (r.A_pos t).ne'), one_mul]
    unfold A
    exact_mod_cast hk
  have hp := (w.below (r.le t)).pickets_singleton a
  let S₀ := GField.lifts (r.le t) {a}
  have hb : w.phaseData.ContactLE S₀ (T t / 2) := by
    apply (w.contactLE _).mono
    simpa [logPrime, w, v] using hr.contact
  obtain ⟨S, hs, hc⟩ := w.exists_thinning (r.le t) hp hb
    (show r.k t ≤ e from Nat.div_le_self ..)
  refine ⟨S, ⟨?_,hc.mono ?_,?_⟩, fun g hg =>
    Finset.mem_singleton.mp (GField.mem_lifts.mp (hs.subset hg))⟩
  · have hv := hs.regular (w.regular_lifts (r.le t) hp) hkp
    rw [show w.below (r.le t) = r.coarse from GField.below_visible ..] at hv
    exact hv
  · apply le_of_eq
    rw [fee, div_eq_mul_one_div (T t) (r.A t ^ 10), ← hk']
    change 2 * (r.k t : ℝ) * (T t / 2) / e = _
    ring
  · rw [w.card_thinning (r.le t) hp hs, hk', Finset.card_singleton, Nat.cast_one, mul_one_div]

variable (r t)

private abbrev send (K : GField) : AbsGal c.P.F →* K.G :=
  K.proj.comp r.cp.emb.galMap.toMonoidHom

private abbrev low0 := r.send r.base

private theorem exists_lift (g : AbsGal c.P.F) (a : Label (r.le t) (r.low0 g)) :
    ∃ u, r.send (r.K t) u = a :=
  LField.exists_of_res_eq r.cp.base_F (r.le t) a.property

private theorem near {g g' : AbsGal c.P.F} (he : GField.res (r.le t) (r.send (r.K t) g) =
    r.low0 g') : r.low0 g = r.low0 g' :=
  (GField.res_proj _ _).symm.trans he

variable {r t}

private theorem Ready.edge (hr : r.Ready t)
    (j : ℕ) (u high : AbsGal c.P.F) (v : FinPlace (r.K t)) (hv : v.p ∉ r.bad)
    (hvq : logPrime v.p ≤ -(-r.y t j - r.span) + 1 / 16)
    (he : r.send (r.K t) high = v.arFrob ℚ * r.send (r.K t) u) :
    c.Reach t j u high := by
  have he' : r.send (r.K t) (high * u⁻¹) = v.arFrob ℚ := by rw [map_mul, map_inv, he]; simp
  obtain ⟨z, hz, htr⟩ := r.cp.trace v (fun h => hv (Finset.mem_insert_of_mem h)) _ he'
  refine ⟨z, fun σ => (hz σ).trans (hr.trace j (Nat.cast_pos.mpr v.p.property.pos) hvq),
    fun s => ?_⟩
  rw [Sheet.low_dot_Y]
  exact congrArg (Word.reduce (hr.height s)) (htr s)

variable [LocalContactSum]

private theorem Ready.pier (hr : r.Ready t) : ∃ p : Pier c t, p.Ok := by
  choose S hS hres using fun g => hr.exists_good (r.low0 g)
  let N : ℕ+ := ⟨r.cells * (S 1).card, mul_pos r.cells_pos
    (Finset.card_pos.mpr (hS 1).regular.nonempty)⟩
  have hN (g) : N.val = r.cells * (S g).card := by rw [(hS g).card_eq (hS 1)]; rfl
  choose base slot₀ ht using fun g =>
    exists_tracks_launch (r.H_pos t) N (hN g) ((hS g).sheet (r.start t)).good
      ((hS g).sheet (r.start t)).fine
  choose low hl using r.exists_lift t
  let lbl g m : Label (r.le t) (r.low0 g) :=
    ⟨((base g).mark m).label, hres g _ ((ht g).label_mem m)⟩
  let δ (θ : Harbor c.P) := (r.K t).localProj r.α (c.P.base.galMap θ.h)
  have hSt (θ : Harbor c.P) : Good r t ((S θ.g).leftMul (δ θ)) :=
    (hS θ.g).translate ((r.K t).localProj_decomp r.α _)
  choose slot hslot using fun (θ : Harbor c.P) =>
    (ht θ.g).shift_launch (θ.j * log c.P.Q) (δ θ)
  let p : Pier c t := {
    K₀ := r.base
    K := r.K t
    le := r.le t
    α := r.α
    bad := r.bad
    anchor := r.anchor
    T := T t
    H := r.H t
    M := exp (T t)
    denom := r.denom t
    b := r.fee t
    n := r.cells
    mesh := fun θ => launch ((S θ.g).leftMul (δ θ)) r.span (r.y t θ.j) r.cells
    B := Shares.uniform N
    slot := slot
    base := base
    γ := fun g m => low g (lbl g m)
    coarse := r.low0
    low := low }
  have htrack (θ) : Tracks (r.H t) (p.mesh θ) (p.line θ) (p.slot θ) := hslot θ
  have hn (g a) : r.low0 (low g a) = r.low0 g :=
    r.near t (by rw [hl]; exact a.property)
  refine ⟨p, {
    T := tick_le t
    size := hr.size
    lowOrder := hr.low
    cost := hr.cost
    bad_card := hr.bad
    unram := fun q h => r.cp.unram _ q (fun h' => h (Finset.mem_insert_of_mem h'))
    anchor := hr.anchor
    bad_anchor := Finset.mem_insert_self _ _
    large := r.large
    unram_anchor := r.cp.unram _ _ r.good
    clear := by rw [GField.card_G]; exact hr.clear
    near := fun g m => r.cp.near (hn g (lbl g m))
    low := fun g a => r.cp.near (show r.low0 (low g a)⁻¹ = r.low0 g⁻¹ from
      by rw [map_inv, map_inv, hn])
    tracks := htrack
    sheet := fun θ => ⟨_,_, (hSt θ).sheet _⟩
    contact := fun θ => (hSt θ).contact
    budget := hr.fee_le
    fits := fun θ hj => (hSt θ).fits hr hj
    strength := ?_
    fee := ?_
    reach := ?_ }⟩
  · intro g m
    change _ ≤ ((base g).mark m).order * exp (((base g).mark m).left)
    rw [(ht g).order, (hS g).order, (ht g).left]
    exact hr.strength _ (((hS g).sheet (r.start t)).partition.le _).1
  · intro θ w hw
    have hu : (p.mesh θ).highOrd p.H = (r.A t)^11 := (hSt θ).order _
    rw [hu]
    exact hr.miss _ w.property hw
  · rintro θ m g a ⟨v, hv, -, -, hvq, he⟩
    apply hr.edge _ (low g a) (p.label θ m) v hv hvq
    rw [GField.res_refl, MonoidHom.id_apply, ← (htrack θ).label] at he
    change r.send (r.K t) (c.P.loc.galMap θ.h * low θ.g (lbl θ.g m)) = _
    rw [map_mul, hl, hl]
    have hδ : r.send (r.K t) (c.P.loc.galMap θ.h) = δ θ :=
      congrArg (r.K t).proj (r.sq.galMap _).symm
    rw [hδ]
    exact he

end Rig

/-- Assuming the discriminant estimate for Galois fields. -/
public theorem pier_of_compass [LocalContactSum] (api : CompassAPI)
    (disc : ∀ bad : Finset Nat.Primes, ∃ d : ℝ, ∀ K : GField,
      (∀ q, q ∉ bad → (FinPlace.ratEquiv.symm q).Unram K) →
      log (NumberField.rootDiscr K) ≤ d + log K.d) :
    PierAPI := by
  intro c h
  obtain ⟨cp⟩ := api c.P h
  obtain ⟨α,hs⟩ := cp.emb.exists_localSquare c.P.loc c.P.base c.P.isometry_base.continuous
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (cp.bad.sup Subtype.val + 29)
  have hf : (⟨q,hprime⟩ : Nat.Primes) ∉ cp.bad := by
    intro hm
    have : q ≤ cp.bad.sup Subtype.val := Finset.le_sup (f := Subtype.val) hm
    omega
  let r : Rig c := ⟨cp, α, hs, _, (Nat.le_add_left ..).trans hq, hf⟩
  obtain ⟨d,hd⟩ := disc cp.bad
  exact (r.eventually_ready d (fun _ => hd _ (cp.unram _))).mono fun _ hr => hr.pier

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
