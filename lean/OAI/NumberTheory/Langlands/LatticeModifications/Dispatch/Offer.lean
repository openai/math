module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Bake
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Ferry
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Dock

/-!
From box packets ("shows") to countable detection by paired probes,
jointly for the prices alone and with one extra toll.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
open Filter Bay Worth Custodian Epic Crate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q} {s : Spire l}

lemma Wing.port {u : l.Quake} (w : Wing u) (ho : u.shape.Ordinary) {d} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ y ∈ w.tube d, Port n y := by
  have cont : Continuous (l.geometry.shift w.foot.base) :=
    Offset.continuous_adel.inv.smul continuous_const
  filter_upwards [FieldSetup.Scope.Quake.moored ho hd w.x
    (w.foot.mask.property.compact.image cont)] with n h y hy
  exact h _ hy.2 (Set.image_mono subset_closure hy.1)

variable {G : ∀ u : l.Quake, u.Pair → u.Pair → Prop}
  {salt : (s.q.Pair → ℝ) → Prop}
  {c d : s.Pair → ℝ}

def Fixed (G : ∀ u : l.Quake, u.Pair → u.Pair → Prop)
    (s : Spire l) (d : s.Pair → ℝ) : Prop :=
  ∀ x y, G _ x.1 y.1 → G _ x.2 y.2 → d x = d y

lemma Paid.glide {t : Probe s} (ht : Paid (G s.q) salt c t)
    (ho : s.q.shape.Ordinary) (hc : 0 ≤ c)
    (fixed : Fixed G s d) (g : s.Pair → ℝ) (hg : g ≤ asks t + d) :
    Glide G s (c+d) g := by
  have pos x (h : (c+d) x < g x) : 0 < asks t x :=
    (hc x).trans_lt (lt_of_add_lt_add_right (h.trans_le (hg x)))
  intro n
  rcases ht.spill with zero | ⟨B,hB,move⟩
  · refine ⟨n,fun _ _ _ _ h => False.elim ?_⟩
    have p := pos _ h
    rw [zero] at p
    exact lt_irrefl _ p
  obtain ⟨m,hl,hr⟩ := ((B.left.port ho hB).and (B.right.port ho hB)).exists
  refine ⟨m, ?_⟩
  intro x y _ _ h
  obtain ⟨z,hz,l,r,cost⟩ := move _ (pos _ h)
  exact ⟨_,_,l,r,hl _ hz.1,hr _ hz.2,
    (hg _).trans (add_le_add cost (fixed _ _ l r).le)⟩

/-- How raw requests change after adding a toll.
Only positive requests need to add exactly, as long as the
trivial probe recovers the toll in full. -/
structure Adds (d : s.Pair → ℝ) (g : Probe s → s.Pair → ℝ) : Prop where
  nonneg : 0 ≤ d
  le t : g t ≤ asks t + d
  eq t x : 0 < asks t x → asks t x + d x ≤ g t x
  trivial : g 0 = d

lemma no_toll : Adds (s := s) 0 asks :=
  ⟨le_rfl,by simp,by simp,asks_zero⟩

private lemma Adds.max_fee {g : Probe s → s.Pair → ℝ} (h : Adds d g)
    (p : ℕ → Probe s) (L : Finset ℕ) (hL : ∃ k ∈ L, p k = 0) :
    maxFee L (fun k => g (p k)) = maxFee L (fun k => asks (p k)) + d := by
  apply le_antisymm
  · refine maxFee_le.mpr ⟨add_nonneg (maxFee_nn _ _) h.nonneg, fun k hk => ?_⟩
    exact (h.le _).trans (add_le_add (maxFee_le (f := fun k => asks (p k)) |>.mp le_rfl |>.2 k hk) le_rfl)
  intro x
  rw [Pi.add_apply, ←le_sub_iff_add_le, maxFee_apply_le]
  obtain ⟨k,hk,pk⟩ := hL
  have b : d x ≤ maxFee L (fun k => g (p k)) x :=
    (le_maxFee_apply ..).mpr (Or.inr ⟨k,hk,by rw [pk,h.trivial]⟩)
  refine ⟨sub_nonneg.mpr b, ?_⟩
  intro j hj
  by_cases hpos : 0 < asks (p j) x
  · exact le_sub_iff_add_le.mpr ((le_maxFee_apply ..).mpr
      (Or.inr ⟨j,hj,h.eq _ _ hpos⟩))
  · exact (le_of_not_gt hpos).trans (sub_nonneg.mpr b)

open Supply PIT

variable {I : Type} {M : Machine I} {w : Lamps M}
  {h : Holders w} {b : Books h.gears}
  (r : PIT.Station I) (D : Deck r.U) (z : Booklet h b s.Pair)

/-- Probes ample for arbitrary finite annual width bounds. -/
private structure Stock (G : ∀ u : l.Quake, u.Pair → u.Pair → Prop)
    (salt : (s.q.Pair → ℝ) → Prop)
    (c d : s.Pair → ℝ) (p : ℕ → Probe s) : Prop where
  paid (k) : Paid (G s.q) salt c (p k)
  ample (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ L : Finset ℕ,
    (∃ k ∈ L, p k = 0) ∧
      ∀ᶠ i in r.U.f, ∀ α, ok r D i α → ‖r.here α.width‖ ≤ C →
        let f := maxFee L (fun k => asks (p k))
        (reg D z i α).gain f (f ⊔ c) ≤ ε ∧
        (reg D z i α).gain (f+d) ((f ⊔ c)+d) ≤ ε

variable {r D z}

private theorem stock (h : Show r D z c d) (m : Menu s.q (G s.q) salt) :
    ∃ p, Stock r D z G salt c d p := by
  classical
  choose L hL cover using fun n : ℕ =>
    h n (show 0 < 1 / ((n : ℝ)+1) by positivity)
  choose N zero paid probe using fun n => Paid.bake m _ (hL n)
  have : Nonempty (Σ n, ↥(N n)) := ⟨0, 0, zero 0⟩
  obtain ⟨g,surj⟩ := exists_surjective_nat (Σ n, ↥(N n))
  let p k : Probe s := (g k).2
  have hp k : Paid (G s.q) salt c (p k) := paid _ _ (g k).2.property
  refine ⟨p,hp, ?_⟩
  intro C ε hε
  obtain ⟨n,hC,he⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε))).exists
  choose k hk using fun t : N n => surj ⟨n,t⟩
  let A := Finset.univ.image k
  have sees t (ht : t ∈ N n) : ∃ j ∈ A, p j = t :=
    ⟨k ⟨_,ht⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), by unfold p; rw [hk]⟩
  let f := maxFee A (fun j => asks (p j))
  have cheap : SmallFee f := .maxFee _ _ fun j _ => (hp j).small
  obtain ⟨M,_,hM⟩ := cheap.bound
  have win : Pays (L n) f := by
    intro B hB y hy
    obtain ⟨t,ht,le⟩ := probe n _ hB _ hy
    obtain ⟨j,hj,rfl⟩ := sees t ht
    exact (le_maxFee_apply ..).mpr (.inr ⟨j,hj,le⟩)
  refine ⟨A,sees 0 (zero n), ?_⟩
  filter_upwards [cover n f cheap.nonneg ⟨M,hM⟩ win] with i hi α e z
  exact (hi α e (z.trans hC)).imp (·.trans he) (·.trans he)

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {H : Fleet R q} {y : ℕ → S.QuakeShape} {t : Terrain l y} {P : Parade H t b}

theorem offer (showing : Show r D z c d) (m : Menu s.q (G s.q) salt)
    (hc : 0 ≤ c) (fixed : Fixed G s d)
    (hs : s.Sane) (disp : P.Display r D z) (hf : Ferries G H)
    {g : Probe s → s.Pair → ℝ} (hg : Adds d g) :
    ∃ p : ℕ → Probe s, (∀ k, Paid (G s.q) salt c (p k)) ∧
      (Worth.Detects r D z c fun k => asks (p k)) ∧
      (Worth.Detects r D z (c+d) fun k => g (p k)) := by
  obtain ⟨p,hp⟩ := stock showing m
  refine ⟨p, hp.paid, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro k
    apply ferry G hf hs.diff disp
    have zero : Fixed G s 0 := fun _ _ _ _ => rfl
    simpa only [add_zero] using
      (hp.paid k).glide hs.ordinary hc zero _ (no_toll.le _)
  · intro C ε hε
    obtain ⟨L,-,hL⟩ := hp.ample C hε
    exact ⟨L, hL.mono fun _ h _ ha ce => (h _ ha ce).1⟩
  · exact fun k => ferry G hf hs.diff disp
      ((hp.paid k).glide hs.ordinary hc fixed _ (hg.le _))
  · intro C ε hε
    obtain ⟨L,h0,hL⟩ := hp.ample C hε
    refine ⟨L, ?_⟩
    filter_upwards [hL] with i h α ha ce
    dsimp only
    rw [hg.max_fee p L h0, ←sup_add]
    exact (h _ ha ce).2

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
