module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Gauze
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Choir
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Recovery receipts

Suppose messages are from separate word factors, and local
sensors approximately recover those factors, up to phase-dependent
permutations. Verify the opposition needed for soundness: use the
choir bound to compare the trimmed sensor aggregate with heating an
entire (scrambled) word. This tag is opposite to cooling the original
word, at any label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity Lab

section

variable {A B D : Alphabet}

/-- Read an old port scrambled by a permutation depending on fresh data.
Negative-temperature tag unchanged. -/
def scrambled (p : Port A B) (σ : D → Equiv.Perm A) : Port A (B.prod D) where
  get x := σ x.2 (p.get x.1)
  put x y := (p.put x.1 ((σ x.2).symm y), x.2)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := by simp

private theorem orbit_scrambled (p : Port A B) (σ : D → Equiv.Perm A) (x y : B.prod D) :
    (scrambled p σ).Orbit x y ↔ (p.trans (.left B D)).Orbit x y := by
  rw [Port.orbit_trans, Port.orbit_left, Port.get_left, Port.get_left]
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change (p.put a ((σ b).symm (σ d (p.get c))), b) = (c,d) ↔ b = d ∧ p.put a (p.get c) = c

  rw [Prod.mk.injEq, and_comm]
  exact and_congr_right (by rintro rfl; rw [Equiv.symm_apply_apply])

private theorem apart_prod {E B' E' : Alphabet}
    {p : Port A E} {q : Port B E} (h : p.Apart q)
    {p' : Port D E'} {q' : Port B' E'} (h' : p'.Apart q') :
    (p.prod p').Apart (q.prod q') := by
  intro x a b
  rw [Port.put_prod, Port.put_prod, Port.put_prod, Port.put_prod]
  exact Prod.ext (h _ _ _) (h' _ _ _)

end

namespace Recipe

variable {G I : Type} {R : Recipe G I}

/-- Read a letter (typically one word factor) scrambled according to phase. -/
def mask (R : Recipe G I) (i : I) {A : Alphabet} (σ : R.Phase i → Equiv.Perm A) :
    Port A (A.prod (R.Cell i)) :=
  scrambled (.refl _) (fun x => σ x.1)

theorem mask_noise (R : Recipe G I) (i : I) {A : Alphabet} (σ : R.Phase i → Equiv.Perm A) :
    (R.mask i σ).Apart ((Port.right _ _).trans (.right _ _)) :=
  fun _ _ _ => rfl

variable [Fintype I]

/-- A factorization of the hidden word and local signal decoders.
Distance-to-decoder bounds kept separate. -/
structure Receipt (R : Recipe G I) where
  digit : I → Alphabet
  split : Gate R.V (fpi digit)
  msg : ∀ i, digit i → R.Phase i
  perm : ∀ i, R.Phase i → Equiv.Perm (digit i)

namespace Receipt

attribute [local implicit_reducible] Stock.full Stock.dry Stock.core

variable (D : Receipt R) {S : Static}

structure Good (C : Climate S) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  message (i : I) (v : R.V) : R.msg i v = D.msg i (D.split v i)
  err (i : I) :
    dist (S.run (R.pickup i (D.digit i) (D.msg i)) (R.ringlet C i))
      (C.tag (R.mask i (D.perm i)) R.theta) ≤ δ / √(Fintype.card I)

private def loc (i : I) : Port (D.digit i) R.stock.Rest :=
  ((Port.coord D.digit i).trans D.split.symm.port).trans (.right _ _)

private def place (i : I) : Port ((D.digit i).prod (R.Cell i)) R.stock.dry :=
  (loc D i).prod (.coord R.Cell i)

private theorem apart (i j : I) (h : i ≠ j) : (place D i).Apart (place D j) :=
  apart_prod (((Port.apart_coord D.digit h).post _).post _) (Port.apart_coord R.Cell h)

private def key (z : R.stock.Fresh) : Equiv.Perm R.V :=
  D.split.toEquiv.trans ((Equiv.piCongrRight (fun i => D.perm i (z i).1)).trans
    D.split.toEquiv.symm)

private theorem decrypts (g : G) (x : R.stock.full) (i : I) :
    D.split ((scrambled (R.word g) (key D)).get x) i =
      (R.mask i (D.perm i)).get ((place D i).get (R.stock.dryPort.get x)) := by
  change D.split (D.split.symm _) i = _
  rw [Gate.apply_symm_apply]
  rfl

variable {C : Climate S} {B δ : ℝ}

private theorem play_port (good : D.Good C δ) (i : I) :
    R.play i = (R.pickup i _ (D.msg i)).trans (place D i) := by
  rw [place, ← R.sock_pickup, Recipe.play]
  have he (x : R.stock.Rest) : R.msg i x.2 = D.msg i ((loc D i).get x) :=
    good.message _ _
  simp only [he]

private theorem oppose (hc : C.Valid) (ht : 0 ≤ R.theta) {A : Alphabet} (q : Port A R.stock.dry)
    (joint : ∀ x y, q.get x = q.get y ↔
      ∀ i, (R.mask i (D.perm i)).get ((place D i).get x) =
        (R.mask i (D.perm i)).get ((place D i).get y))
    (g : G) :
    S.run R.stock.corePort ((R.palette C).x g) + S.run R.stock.dryPort (C.tag q R.theta) = 0 := by
  let p := scrambled (R.word g) (key D)
  have warm : S.run R.stock.dryPort (C.tag q R.theta) = C.tag p R.theta := by
    rw [← C.tag_trans]
    apply hc.tag_eq_hot ht
    intro x y
    rw [Port.get_trans, Port.get_trans, joint, ← D.split.toEquiv.injective.eq_iff,
      funext_iff]
    apply forall_congr'
    intro i
    rw [← decrypts D g x, ← decrypts D g y]
    rfl
  have cold : S.run R.stock.corePort ((R.palette C).x g) = C.tag p (-R.theta) := by
    change S.run _ (C.tag (R.word g) _) = _
    rw [← C.tag_trans]
    exact hc.tag_eq_cold (neg_nonpos.mpr ht) (fun _ _ => (orbit_scrambled ..).symm)
  rw [warm, cold, ← hc.tag_add, neg_add_cancel, hc.tag_zero]

theorem sound [Nonempty I] (hc : C.Valid) (acc : R.Accord B) (good : D.Good C δ) :
    (R.palette C).Sound B δ := by
  apply acc.sound hc
  intro r hr
  let x (i : I) := S.run (R.pickup i _ (D.msg i)) (R.ringlet C i)
  let n : ℝ := Fintype.card I
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let e := δ + 10 * Real.exp (-((r * √n / 10)^2))
  have he : 0 ≤ e := add_nonneg good.nonneg (by positivity)
  have env (i : I) : Envelope (x i) (10 / √n) :=
    acc.sensor_envelope hc ..
  obtain ⟨A, q, W, E, joint, mean, err, realizes, locs⟩ :=
    choir hc (place D) (fun i => R.mask i (D.perm i)) (apart D) x R.theta r
      (fun i => (env i).mean_trim r hr)
  refine ⟨E, W, ?_, realizes, mean, ?_⟩
  · intro i
    rw [R.palette_z_eq, play_port D good, Rack.run_trans]
    exact locs i
  intro g
  have localErr (i : I) :
      dist (trim r (x i)) (C.tag (R.mask i (D.perm i)) R.theta) ≤ e / √n := by
    apply (dist_triangle _ (x i) _).trans
    rw [dist_comm _ (x i)]
    apply (add_le_add ((env i).tail r hr) (good.err i)).trans_eq
    rw [div_div_eq_mul_div]
    dsimp only [e, n]
    ring

  have distErr : dist W (C.tag q R.theta) ≤ e := by
    apply le_of_sq_le_sq _ he
    calc
      _ ≤ ∑ _i : I, (e / √n)^2 := err.trans <| Finset.sum_le_sum
        (fun i _ => pow_le_pow_left₀ dist_nonneg (localErr i) 2)
      _ = e^2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, Real.sq_sqrt np.le]
        exact mul_div_cancel₀ _ np.ne'
  change dist (S.run R.stock.corePort _ + S.run R.stock.dryPort _) 0 ≤ e
  rw [← oppose D hc acc.theta.le q joint g, ← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  apply (dist_coneAdd_le ..).trans
  rwa [dist_self, zero_add, Rack.dist_run]

end Receipt
end Recipe
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
