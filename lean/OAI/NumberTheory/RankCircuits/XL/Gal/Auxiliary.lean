module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Loom
public import OAI.NumberTheory.RankCircuits.XL.Gal.TW
public import OAI.NumberTheory.RankCircuits.XL.Gal.Spray
public import OAI.NumberTheory.RankCircuits.XL.Gal.Thin
public import OAI.NumberTheory.RankCircuits.XL.Gal.Trace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p : Nat.Primes}

/-- In the normalized absolutely irreducible setting there is no
infinitesimal stabilizer in sl. -/
lemma Anchor.swing_injective (a : Anchor p) : Function.Injective a.bar.swing := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have comm (g) : x.val * a.bar.rho g = a.bar.rho g * x.val :=
    sub_eq_zero.mp (congrFun hx g)
  have sig := comm conjInf
  rw [a.sigma] at sig
  have h1 := congrArg (fun m => m 0 1) sig
  have h2 := congrArg (fun m => m 1 0) sig
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  simp at h1 h2
  have hu := congrArg (fun m => m 0 1) (comm a.h)
  have tr := sl_trace x
  rw [Matrix.trace_fin_two] at tr
  have vanish {z : ZMod p} (e : z + z = 0) : z = 0 := by
    rw [← two_mul, mul_eq_zero] at e
    exact e.resolve_left (residue_two a.three_le)
  have e1 := vanish (eq_neg_iff_add_eq_zero.mp h1.symm)
  have e2 := vanish (eq_neg_iff_add_eq_zero.mp h2)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, e1, a.upper, mul_one, zero_mul, mul_zero,
    one_mul, add_zero, zero_add] at hu
  rw [hu] at tr
  have e3 := vanish tr
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact hu.trans e3
  · exact e1
  · exact e2
  · exact e3

namespace Auxiliary

variable {a : Anchor p} {S Q : Finset Nat.Primes}

abbrev Charts (a : Anchor p) (S : Finset Nat.Primes) :=
  (q : S) → Gauge (a.bar.here q.val)

def room (a : Anchor p) (S Q : Finset Nat.Primes) : Set (Packet a) :=
  {V | ∀ q ∉ S ∪ Q, V.Ur q}

def localVals (b : Charts a S) : Set (Packet a → QL p) :=
  {f | ∃ q : S, ∃ g i j, f = fun V => ((b q).slice (V.here q.val)).rho g i j}

def jets (b : Charts a S) (Q : Finset Nat.Primes) :=
  spray (room a S Q) Packet.toLifting (localVals b)

variable {b : Charts a S} {d : GQ → Mat (ZMod p)}

lemma jets_le (b : Charts a S) (Q) : jets b Q ≤ a.bar.tangent :=
  spray_le ..

lemma jets_detect (hd : d ∈ jets b Q) (h : ∀ g, (d g).trace = 0) : d = 0 := by
  obtain ⟨ι, _, z, _, T, _, rfl⟩ := hd
  refine T.jet_zero.mpr (Packet.trace_gen z (fun g => ?_))
  exact ⟨(T.jet_trace g).mem, (T.jet_trace g).eq.trans (h g)⟩

lemma jets_ur (hd : d ∈ jets b Q) {q} (hq : q ∉ S ∪ Q) {g} (hg : g ∈ inertia q) :
    d (loc q g) = 0 := by
  obtain ⟨ι, _, z, hz, T, _, rfl⟩ := hd
  exact (T.jet_tick _).match_d T.mat_one (fun i => hz i q hq g hg)

lemma pool_here {ι : Type} (z : ι → Packet a) (q : Nat.Primes) :
    EntriesIn (pool (Packet.toLifting ∘ z)) (fun i => (z i).here q) :=
  fun g => pool_in _ (loc q g)

lemma jets_local (hd : d ∈ jets b Q) (q : S) :
    ∃ x : sl p, ∀ g, d (loc q.val g) = a.bar.swing x (loc q.val g) := by
  obtain ⟨ι, _, z, _, T, hT, rfl⟩ := hd
  let w i := (z i).here q.val
  let v i := (b q).slice (w i)
  let back i := (b q).back (w i)
  have bb := T.mat_tick (X := back) ((b q).generate (pool_here z q.val)).2
    (fun i => (b q).back_reduction _)
  obtain ⟨x, hx⟩ := a.bar.motion_swing (residue_two a.three_le) (T.md back)
  refine ⟨x, fun g => ?_⟩
  let t := loc q.val g
  have vs : T.MTick (fun i => (v i).rho g) (a.bar.rho t) 0 := by
    have hv := (b q).entries_slice (pool_here z q.val) g
    intro i j
    let f : Packet a → QL p := fun V => ((b q).slice (V.here q.val)).rho g i j
    exact ⟨hv i j, fun k => (v k).reduction g i j, hT f ⟨q,g,i,j,rfl⟩⟩
  have each (i) : (z i).rho t * back i = back i * (v i).rho g := by
    change (w i).rho g * (b q).back (w i) = _ * ((b q).slice (w i)).rho g
    unfold back
    rw [Gauge.slice_rho, ← mul_assoc, ← mul_assoc, Gauge.back_spin, one_mul]
  have e := ((T.jet_tick t).mul bb).match_d (bb.mul vs) each
  rw [mul_one, mul_zero, add_zero] at e
  rw [hx, Resid.motion_apply, eq_sub_iff_add_eq]
  exact e

def augment (t : jets b Q × sl p) : a.bar.tangent :=
  ⟨_, add_mem (jets_le b Q t.1.property) (a.bar.swing_jet t.2)⟩

lemma augment_inj : Function.Injective (augment (b := b) (Q := Q)) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ h
  have he : d.val + a.bar.swing x = e.val + a.bar.swing y := congrArg Subtype.val h
  have hz : d.val - e.val = 0 := by
    apply jets_detect (sub_mem d.property e.property)
    have : d.val - e.val = a.bar.swing (y-x) := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add, he, add_comm]
    rw [this, Resid.swing_def]
    exact a.bar.motion_trace _
  obtain rfl : d = e := Subtype.ext (sub_eq_zero.mp hz)
  exact Prod.ext rfl (a.swing_injective (add_left_cancel he))

def coc (t : jets b Q × sl p) : GQ → sl p := (a.bar.cocMap (augment t)).val

lemma coc_inj : Function.Injective (coc (b := b) (Q := Q)) :=
  fun _ _ he => augment_inj (a.bar.cocMap_injective (Subtype.ext he))

lemma coc_val (t : jets b Q × sl p) (g) :
    (coc t g).val = (t.1.val g + a.bar.swing t.2 g) * a.bar.rho g⁻¹ := rfl

lemma coc_framed (hur : ∀ q ∉ S, a.bar.Ur q) (t : jets b Q × sl p) :
    ∃ m, a.bar.Framed S Q (coc t) m := by
  choose x hx using jets_local t.1.property
  refine ⟨(fun q => -(x q + t.2)), (a.bar.cocMap (augment t)).property, ?_, ?_⟩
  · intro q hq g hg
    apply Subtype.ext
    have h : a.bar.rho (loc q g) = 1 := hur q
      (fun hm => hq (Finset.mem_union_left Q hm)) g hg
    rw [coc_val, jets_ur t.1.property hq hg, Resid.swing_def, Resid.motion_apply, h,
        one_mul, mul_one, sub_self, add_zero, zero_mul]
    rfl
  · intro q g
    rw [map_neg, neg_sub_neg, ← a.bar.swing_coc]
    apply Subtype.ext
    rw [coc_val, Resid.Jet.coc_val, hx, map_add]
    rfl

abbrev Still (a : Anchor p) (S : Finset Nat.Primes) :=
  (q : S) → (a.bar.here q.val).fixSl

def still (a : Anchor p) (S : Finset Nat.Primes) :=
  ∑ q : S, (a.bar.here q.val).h0

set_option maxHeartbeats 1000000 in
lemma extra_size (a : Anchor p) (S) :
    Nat.card (sl p × Still a S) = (p : ℕ) ^ (3 + still a S) := by
  rw [Nat.card_prod, pow_add, Thin.card_module p (sl p), finrank_sl, Nat.card_pi,
      still, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  simpa only [Resid.h0] using Thin.card_module p (a.bar.here x.val).fixSl

def framedSet (a : Anchor p) (S Q : Finset Nat.Primes) : Set ((GQ → sl p) × ({q // q ∈ S} → sl p)) :=
  {z | a.bar.Framed S Q z.1 z.2}

lemma inject (hur : ∀ q ∉ S, a.bar.Ur q) (b : Charts a S) (Q) :
    ∃ f : jets b Q × (sl p × Still a S) → framedSet a S Q, Function.Injective f := by
  choose m hm using coc_framed (b := b) (Q := Q) hur
  have h (d : jets b Q) (x : sl p) (y : Still a S) :
      a.bar.Framed S Q (coc (d,x)) (fun q => m (d,x) q + (y q).val) := by
    obtain ⟨h₁,h₂,h₃⟩ := hm (d,x)
    refine ⟨h₁,h₂,fun q g => ?_⟩
    have hy : a.bar.adj (loc q.val g) (y q).val = (y q).val := by
      apply Eq.trans _ ((y q).property g)
      apply Subtype.ext
      rw [Resid.adj_val, Resid.adj_val, GRes.here_rho, GRes.here_rho, map_inv (loc _)]
    rw [h₃ q g, map_add, hy, add_sub_add_right_eq_sub]
  refine ⟨fun t => ⟨(coc (t.1,t.2.1), fun q => m (t.1,t.2.1) q + (t.2.2 q).val), h ..⟩, ?_⟩
  rintro ⟨d,x,y⟩ ⟨d',x',y'⟩ e
  have e₁ : (d,x) = (d',x') := coc_inj (congrArg Prod.fst (congrArg Subtype.val e))
  cases e₁
  refine Prod.ext rfl (Prod.ext rfl (funext fun q => Subtype.ext ?_))
  exact add_left_cancel (congrFun (congrArg Prod.snd (congrArg Subtype.val e)) q)

private lemma thin_finset {A : Type} {s : Set A} {n : ℕ}
    (h : ∀ t : Finset A, (t : Set A) ⊆ s → t.card ≤ (p : ℕ)^n) :
    Thin p n s := by
  have fin : s.Finite := by
    by_contra hi
    obtain ⟨t, ht, e⟩ := Set.Infinite.exists_subset_card_eq hi ((p : ℕ)^n + 1)
    have := h t ht
    omega
  refine ⟨fin, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s fin]
  exact h _ (by simp)

lemma jets_thin (hur : ∀ q ∉ S, a.bar.Ur q) (b : Charts a S)
    {h : ℕ} (ht : Thin p (h+2) (framedSet a S Q)) :
    still a S + 1 ≤ h ∧ Thin p (h - (still a S + 1)) (jets b Q) := by
  obtain ⟨f, hf⟩ := inject hur b Q
  have hall := ht.inj _ hf
  have he := extra_size a S
  have hlo := hall.inj (fun y => (0,y)) (fun _ _ e => congrArg Prod.snd e)
  have hn : 3 + still a S ≤ h+2 :=
    (Nat.pow_le_pow_iff_right p.2.one_lt).mp (he.ge.trans hlo.2)
  exact ⟨by omega, hall.cancel he.ge (by omega)⟩

lemma power {e : ℕ} (h : Thin p e (jets b Q)) :
    ∃ gs : Fin e → GQ, Anchor.Power b Q gs := by
  let f (g : GQ) : jets b Q →ₗ[ZMod p] ZMod p :=
    { toFun := fun d => (d.val g).trace
      map_add' _ _ := Matrix.trace_add ..
      map_smul' c x := Matrix.trace_smul c (x.val g) }
  obtain ⟨gs,hg⟩ := h.detect f (fun d hd => Subtype.ext (jets_detect d.property hd))
  refine ⟨gs, ?_⟩
  intro ι _ z hz R hv ht
  suffices hm : EntriesIn R (Packet.toLifting ∘ z) from hm.traces
  refine pool_test fun T hk => ?_
  have hm : T.jet ∈ jets b Q := by
    refine ⟨ι, inferInstance, z, hz, T, ?_, rfl⟩
    rintro _ ⟨q,g,i,j,rfl⟩
    have he := (b q).entries_slice (pool_here z q.val) g i j
    exact (hk ⟨he,hv q g i j⟩).2
  exact congrArg Subtype.val (hg ⟨_,hm⟩ fun j =>
    (T.jet_trace (gs j)).zero_d (hk ⟨(T.jet_trace _).mem, ht j⟩))

theorem auxiliary [TW] (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5)
    (a : Anchor p) (had : a.bar.Adequate)
    (S : Finset Nat.Primes) (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q)
    (b : Charts a S) :
    ∃ e h : ℕ, e + (∑ q : S, (a.bar.here q.val).h0) + 1 = h ∧
      ∀ n : ℕ, 1 ≤ n →
      ∃ Q : Finset Nat.Primes, Q.card = h ∧ a.Aux S n Q ∧
      ∃ gs : Fin e → GQ, Anchor.Power b Q gs := by
  obtain ⟨h, he⟩ := TW.primes hp a had S hm hur
  have one (n) (hn : 1 ≤ n) :
      ∃ Q : Finset Nat.Primes, Q.card = h ∧ a.Aux S n Q ∧
        still a S + 1 ≤ h ∧ Thin p (h - (still a S + 1)) (jets b Q) := by
    obtain ⟨Q,hc,hq,hf⟩ := he n hn
    exact ⟨Q,hc,hq,jets_thin hur b (thin_finset (fun t ht => hf t (fun _ hz => ht hz)))⟩
  obtain ⟨_,_,_,hl,_⟩ := one 1 le_rfl
  refine ⟨h - (still a S + 1), h, ?_, fun n hn => ?_⟩
  · rw [add_assoc]; exact Nat.sub_add_cancel hl
  · obtain ⟨Q,hc,hq,_,ht⟩ := one n hn
    exact ⟨Q,hc,hq,power ht⟩

end Auxiliary

end OAI.NumberTheory.RankCircuits.XL.Gal
