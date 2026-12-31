module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Duplex

/-!
# Two postings on one rig

We want to purchase a season for a specific capacity test, and
within that season to compare costs with those of a secondary campaign.
Here: repeat the ordinary series construction but using axes on a
common rig for both. Also supply the cost comparison for the rebooking
at a subplaque.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust

open Wall Supply PIT Mandate Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {H : Head P}

/-- Replacement axes on unchanged rigs. -/
structure Rebook (H : Head P) where
  fst : Book H
  alternate (b : Bool) : Axis (fst.Q b)

abbrev Rebook.snd (z : Rebook H) : Book H :=
  ⟨z.fst.n, z.fst.d, fun b => ⟨z.fst.rig b, z.alternate b⟩⟩

private lemma issue_both {T : Bank l} {F : Face} {v v' : Mint T} {A A' : ℚ}
    (h : v.Backed F A) (h' : v'.Backed F A') (n : ℕ+) :
    ∃ (w : Rotor T F) (a : Axis w.Q),
      w.Spends v n ∧ (Rotor.mk w.X a).Spends v' n := by
  have t := h.trade n
  have t' := h'.trade n
  obtain ⟨X, e, px⟩ := t.issue h.coin
  obtain ⟨Y, f, py⟩ := t'.issue h'.coin
  obtain ⟨Z, ⟨i⟩, ⟨j⟩⟩ := T.k.epoch.armed.upper X Y
  have full := Rotor.full (H := T) (F := F) Z
  have p := t.up i px
  have p' := t'.up j py
  obtain ⟨a, ha⟩ := Axis.exists_fee full (t.eff p)
  obtain ⟨a', ha'⟩ := Axis.exists_fee full (t'.eff p')
  rw [← ha] at p
  rw [← ha'] at p'
  exact ⟨⟨Z, a⟩, a', p, p'⟩

/-- Two seasons can coexist on shared rig choices. -/
theorem rebook [HaveLocale] {q q' : Policy H}
    (s : q.Signed) (s' : q'.Signed) (W : ℝ) :
    ∃ z : ℕ → Rebook H, Series (fun i => (z i).fst) q W ∧ Series (fun i => (z i).snd) q' W := by
  obtain ⟨e, h⟩ := s.series W
  choose w a post using
    fun i b => issue_both (s.backed b) (s'.backed b) (e i).n
  exact ⟨fun i => ⟨⟨(e i).n, (e i).d, w i⟩, a i⟩,
    ⟨h.null, fun i => ⟨s, fun b => (post i b).1, (h.posted i).run, (h.posted i).buffer⟩⟩,
    ⟨h.null, fun i => ⟨s', fun b => (post i b).2, (h.posted i).run, (h.posted i).buffer⟩⟩⟩

/-- Rebooking for a smaller plaque with unchanged sealing geometry. -/
abbrev trim (q : Policy H) (m : Bool → S.FanMap) : Policy H :=
  { q with mark := m }

variable {q : Policy H} {m : Bool → S.FanMap} (sub : ∀ b, (m b).Sub (q.mark b))
include sub

lemma sign (s : q.Signed) : (trim q m).Signed :=
  ⟨s.shelf, s.pos, s.wider, s.relay, fun b => (s.aligned b).sub (sub b), s.ready, s.mist, s.spectrum⟩

variable [HaveLocale]

/-- At each actual point the trimmed unit toll is no larger. -/
lemma unit_le (z : Rebook H) (s : q.Signed) (b : Bool) :
    z.snd.unit (trim q m) b ≤ z.fst.unit q b := by
  change ((trim q m).commission b).toll z.fst.n ≤ (q.commission b).toll z.fst.n
  unfold Mint.toll
  -- switch domains via s.relay.peak to the Lounge reading
  rw [← s.relay.peak]
  intro x
  obtain ⟨_, ready⟩ := s.ready
  beta_reduce
  rw [s.relay.read ready ((s.aligned b).sub (sub b)), s.relay.read ready (s.aligned b)]
  exact q.lounge.toll_sub (sub b) _ x

/-- Thus on each pole, the actual bills compare as well. -/
lemma bill_le {z : Rebook H} {W : ℝ}
    (s : z.fst.Posted q W) (s' : z.snd.Posted (trim q m) W)
    (b : Bool) {u u' : ℚ} (nn : 0 ≤ u') (le : u' ≤ u) (x : P.s.Pair) :
    z.snd.bill b u' (H.k.province.site _ (pole P.s b x)) ≤
      z.fst.bill b u (H.k.province.site _ (pole P.s b x)) := by
  rw [s.read, s'.read]
  exact mul_le_mul (Rat.cast_le.mpr le) (unit_le sub z s.toSigned b _)
    (s'.unit_bounds b _).1 (Rat.cast_nonneg.mpr (nn.trans le))

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Adjust
