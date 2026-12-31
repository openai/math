module

public import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight

/-!
# Pressure on a fixed trait

Tag valuations distinct at exchanges. In particular at exact polynomial
accuracy there (or high enough for a fixed choice of nonzero
parameter), opening the signet is automatic.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Polynomial Filter Wall

/-! Compare after allowing parameter power error. -/

namespace Wall.FieldOver

variable {G : Ground} (K : FieldOver G) {t : unitBall K.K}
  {z : Tag G.p K.K} {q : G.k[X]} {N : Option ℕ+}

private lemma norm_capped (h : lockAt K z t q N)
    (m : ℕ) (hm : ∀ n, N = some n → m ≤ n.val) :
    max ‖z.α.coeff 0‖ (‖t‖ ^ m) = max ‖K.evalAt t q‖ (‖t‖ ^ m) := by
  obtain ⟨b,h⟩ := h
  rw [h, K.coeff0_adjust, norm_neg]
  have t1 : ‖t‖ ≤ 1 := t.2
  have e : ‖Precision.power t N * b‖ ≤ ‖t‖ ^ m := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) b.2).trans ?_
    cases N with
    | none => simp only [Precision.power, norm_zero]; positivity
    | some n => simpa only [Precision.power, norm_pow] using
        pow_le_pow_of_le_one (norm_nonneg _) t1 (hm n rfl)

  refine le_antisymm (max_le ?_ (le_max_right ..)) (max_le ?_ (le_max_right ..))
  · exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max le_rfl e)
  · have hs := IsUltrametricDist.norm_add_le_max
      (K.evalAt t q + Precision.power t N * b) (-(Precision.power t N * b))
    rw [add_neg_cancel_right, norm_neg] at hs
    exact hs.trans (max_le_max le_rfl e)

private lemma norm_dvd {k : ℕ} (h : X ^ k ∣ q) :
    ‖K.evalAt t q‖ ≤ ‖t‖ ^ k := by
  obtain ⟨r,rfl⟩ := h
  rw [map_mul, map_pow, norm_mul, norm_pow, show K.evalAt t X = t from aeval_X t]
  exact mul_le_of_le_one_right (by positivity) (K.evalAt t r).2

end Wall.FieldOver

private lemma uncapped {u v r : ℝ} (h : max u r = max v r) (hr : r < u) : u = v := by
  rw [max_eq_left hr.le] at h
  have h' : r < v := (lt_max_iff.mp (h ▸ hr)).resolve_right (lt_irrefl _)
  exact h.trans (max_eq_left h'.le)

private lemma tops {a b c d r : ℝ}
    (h : max a r = max c r) (k : max b r = max d r)
    (s : r < max a b) : max a b = max c d := by
  refine uncapped ?_ s
  have aux (a b : ℝ) : max (max a b) r = max (max a r) (max b r) := by
    rw [max_assoc a, max_assoc a, max_left_comm r, max_self]
  rw [aux, h, k, aux]

namespace Wall.FieldOver

private lemma peak {G : Ground} (K : FieldOver G)
    {t : unitBall K.K} (s : ‖t‖ < 1)
    {x y : G.k[X]} {e : ℕ}
    (a : X ^ e ∣ x) (b : X ^ e ∣ y) (c : x.coeff e ≠ y.coeff e) :
    max ‖K.evalAt t x‖ ‖K.evalAt t y‖ = ‖t‖ ^ e := by
  refine le_antisymm (max_le (K.norm_dvd a) (K.norm_dvd b)) ?_
  by_cases h : x.coeff e = 0
  · rw [h] at c
    exact le_max_of_le_right (K.norm_evalAt s b c.symm).ge
  · exact le_max_of_le_left (K.norm_evalAt s a h).ge

end Wall.FieldOver

namespace Wall.Shape.Rattle
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {r : S.Rattle} {A : Ordnance S}
  {C : Scene S F} {t : unitBall F.K}

/-- Numeric formula to recover order on a hot slot from actual tags. -/
public theorem Spark.Valid.norm_eq {o : r.Spark A} (v : o.Valid)
    (ac : A.Active C t) (i a) (h : (r.tip i).info = some a) :
    max ‖(C.tag (r.left h)).α.coeff 0‖ ‖(C.tag (r.right h)).α.coeff 0‖ = ‖t‖ ^ o.order i := by
  obtain ⟨e,he⟩ := ac.compatible
  have lock j : lockAt F (C.tag j) t (A.T.q j) (A.N j) :=
    ⟨e j,he j⟩
  have m := F.peak ac.small (v.dvd_left i a h) (v.dvd_right i a h) (v.ne i a h)

  have s : ‖t‖ ^ (o.order i + 1) < ‖t‖ ^ o.order i :=
    pow_right_strictAnti₀ (norm_pos_iff.mpr ac.nonzero) ac.small (Nat.lt_succ_self _)
  exact (tops
    (F.norm_capped (lock _) _ (v.lt_left i a h)).symm
    (F.norm_capped (lock _) _ (v.lt_right i a h)).symm (m.symm ▸ s)).symm.trans m

/-- valid spark exists → supplied order valid if given by actual-tag norm test. -/
public theorem Spark.valid_at (ac : A.Active C t)
    (ready : ∃ o : r.Spark A, o.Valid)
    (o : r.Spark A)
    (ord : ∀ i a (h : (r.tip i).info = some a),
      max ‖(C.tag (r.left h)).α.coeff 0‖ ‖(C.tag (r.right h)).α.coeff 0‖ = ‖t‖ ^ o.order i) :
    o.Valid := by
  obtain ⟨q,v⟩ := ready
  have mono := pow_right_strictAnti₀ (norm_pos_iff.mpr ac.nonzero) ac.small
  have eq i a (h : (r.tip i).info = some a) : q.order i = o.order i :=
    mono.injective ((v.norm_eq ac i a h).symm.trans (ord i a h))
  exact {
    pos i a h := eq i a h ▸ v.pos i a h
    dvd_left i a h := eq i a h ▸ v.dvd_left i a h
    dvd_right i a h := eq i a h ▸ v.dvd_right i a h
    ne i a h := eq i a h ▸ v.ne i a h
    lt_left i a h := eq i a h ▸ v.lt_left i a h
    lt_right i a h := eq i a h ▸ v.lt_right i a h
  }

end Wall.Shape.Rattle

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {I : Type}
  {g : Rise l I} {z : g.Tags}

namespace Signet

private lemma stir {s : Signet l I} (fit : s.Fits z)
    (i : I) (x y : S.clock.Panel)
    (ne : ‖(z i x).α.coeff 0‖ ≠ ‖(z i y).α.coeff 0‖)
    (m : ℕ)
    (high : ‖s.t‖ ^ m < max ‖(z i x).α.coeff 0‖ ‖(z i y).α.coeff 0‖)
    (dx : ∀ n, s.N i x = some n → m ≤ n.val)
    (dy : ∀ n, s.N i y = some n → m ≤ n.val) :
    ∃ e, s.Splits i x y e := by
  have a := l.field.norm_capped (fit i x) m dx
  have b := l.field.norm_capped (fit i y) m dy
  obtain ⟨e,u,v,w⟩ := l.field.locate_split s.small (s.vanish i x) (s.vanish i y) (by
    intro eq
    rw [eq, ← b] at a
    rcases lt_max_iff.mp high with h|h
    · exact ne (uncapped a h)
    · exact ne.symm (uncapped a.symm h))
  rw [tops a b high, l.field.peak s.small u v w] at high
  have em : e.val < m := lt_of_not_ge fun h =>
    high.not_ge (pow_le_pow_of_le_one (norm_nonneg _) s.small.le h)
  exact ⟨e,u,v,w,fun n h => em.trans_le (dx n h),fun n h => em.trans_le (dy n h)⟩

/-- At fixed t, any fitted signet opens provided exchanged panels have
precision high enough (or exact). -/
public theorem open_high [Finite I] (t : unitBall l.field.K)
    (gal : ∀ i, (g.y i).Ordinary ∨ ∃ x y, (g.y i).Adjacent x y ∧
      ‖(z i (.inl x)).α.coeff 0‖ ≠ ‖(z i (.inl y)).α.coeff 0‖) :
    ∃ m : ℕ, ∀ s : Signet l I, s.t = t → s.Fits z →
      (∀ i x y, (g.y i).Adjacent x y →
        (∀ n, s.N i (.inl x) = some n → m ≤ n.val) ∧
        (∀ n, s.N i (.inl y) = some n → m ≤ n.val)) →
      s.Opens g := by
  by_cases ht : ‖t‖ < 1
  swap
  · exact ⟨0,fun s eq => (ht (eq ▸ s.small)).elim⟩
  have high : ∀ᶠ m : ℕ in atTop, ∀ i x y,
      ‖(z i x).α.coeff 0‖ ≠ ‖(z i y).α.coeff 0‖ →
      ‖t‖ ^ m < max ‖(z i x).α.coeff 0‖ ‖(z i y).α.coeff 0‖ := by
    simp_rw [eventually_all]
    intro i x y ne
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).eventually (gt_mem_nhds ?_)
    rcases lt_or_gt_of_ne ne with h|h
    · exact lt_max_of_lt_right ((norm_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((norm_nonneg _).trans_lt h)
  obtain ⟨m,r⟩ := high.exists
  refine ⟨m, ?_⟩
  rintro s rfl fit sure i
  rcases gal i with h | ⟨x,y,a,ne⟩
  · exact Or.inl h
  obtain ⟨dx,dy⟩ := sure i x y a
  obtain ⟨e,split⟩ := stir (g := g) fit i _ _ ne m (r i _ _ ne) dx dy
  exact Or.inr ⟨x,y,e,a,split⟩

public theorem open_exacts [Finite I] (s : Signet l I)
    (fit : s.Fits z)
    (gal : ∀ i, (g.y i).Ordinary ∨ ∃ x y, (g.y i).Adjacent x y ∧
      ‖(z i (.inl x)).α.coeff 0‖ ≠ ‖(z i (.inl y)).α.coeff 0‖)
    (ex : ∀ i x y, (g.y i).Adjacent x y →
      s.N i (.inl x) = none ∧ s.N i (.inl y) = none) :
    s.Opens g := by
  obtain ⟨m,u⟩ := open_high (z := z) s.t gal
  refine u s rfl fit fun i x y a => ?_
  obtain ⟨l,r⟩ := ex i x y a
  simp [l,r]

end Signet

public theorem Diadem.exchange_exact [Fintype I] [DecidableEq I]
    (D : Diadem g) (op : D.Opens)
    (ex : ∀ i x y, (g.y i).Adjacent x y →
      D.stamp.N i (.inl x) = none ∧ D.stamp.N i (.inl y) = none) :
    (D.rattle op).Exact D.A.N := by
  intro i a h
  obtain ⟨b,rfl⟩ := D.rattle_pivot op h
  simp only [Signet.precision, D.rattle_left op b, D.rattle_right op b]
  exact ex _ _ _ b.adjacent

end OAI.NumberTheory.Langlands.LatticeModifications
