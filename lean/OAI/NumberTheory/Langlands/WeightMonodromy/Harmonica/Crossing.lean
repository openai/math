module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Cassette
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tape
public import OAI.ArithmeticGeometry.Langlands.Codec.Carries
import OAI.NumberTheory.Langlands.Traffic
import OAI.NumberTheory.Langlands.Indep
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Near charges
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands Combinatorics.Langlands SetTheory.Langlands

open Real _root_.Filter

private lemma traffic {Ω W : Type} [Finite Ω] [Nonempty Ω] (r s : Reading Ω)
    {e : Ω → W} {k} (h : Few k e)
    (he : ∀ w v, e w = e v → r.part.same w v → s.part.same w v) :
    r.traffic s ≤ log k := by
  obtain ⟨x, hx⟩ := r.exists_degree s
  let f (w : r.part.cell x) := s.part.label w
  have hh : Few k f := (h.comp Subtype.val).of_ker fun w v t => Quotient.sound
    (he _ _ t (Partn.same.trans (Partn.same.symm w.property) v.property))
  unfold Reading.traffic
  apply log_nat_mono
  rw [hx]
  exact (Set.ncard_le_ncard (show _ ⊆ Set.range f from
    by rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩)).trans hh.ncard_le

public lemma toll {Ω W : Type} [Finite Ω] [Nonempty Ω] (r s : Reading Ω)
    {e : Ω → W} {k} (h : Few k e)
    (he : ∀ w v, e w = e v → (r.part.same w v ↔ s.part.same w v)) :
    r.toll s ≤ 2 * log k := by
  rw [Reading.toll, two_mul]
  exact add_le_add (traffic _ _ h (fun w v e => (he w v e).mp))
    (traffic _ _ h (fun w v e => (he w v e).mpr))

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT Panel Word

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (c : Codec E K) (R : Rows G K) {b n : ℕ}

variable {M : Type} [Finite M] [AddCommGroup M]
variable {m : ℕ}
local notation "I" => Fin (m^2)
local notation "Ω" => Deck (Tape R n) I M
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {P : Panel (Deck (Tape R n) (Fin (m^2)) M) C D} {X : C} {A η : ℝ}
variable {ι : Type} [Fintype ι] {L : Layout X ι}

variable (hb : b ≤ n)

private def view (g : G) (w : Ω) :=
  c.high hb (redVec n (R.row g) ⬝ᵥ (w.1 ()))

omit [Finite M] [AddCommGroup M] in
private lemma view_eq (g : G) (w v : Ω) :
    (wrap (glance c R hb g)).part.same w v ↔ view c R hb g w = view c R hb g v := by
  rw [wrap, Reading.part_prod, Partn.same_prod, Reading.part_bot, and_iff_left Partn.same_bot,
    glance, Tile.peek_part _ _ ((row_prim R g).map _)]
  unfold view
  rw [← Tile.incl_suf_word, ← Tile.incl_suf_word, (incl_injective _).eq_iff]
  refine ⟨fun h => congrFun h (), fun h => ?_⟩
  exact funext (fun _ => h)

open NumberField

@[expose] public def Paid (b : ℕ) (d : M → Tape R n) (g : G) :=
  ∀ i, ∃ z : 𝓞 E, redVec n (R.row g) ⬝ᵥ d i () = c.red n z ∧ house (z:E) ≤ c.base ^ b

@[expose] public def cost (r : ℝ) :=
  √(200 * r * (1 + 2 * log (↑(c.carry * c.carryBound 1) : ℝ)))

variable {c R} {d : M → Tape R n} {g : G}

private def bend (d : M → Tape R n) : Equiv.Perm Ω where
  toFun w := (w.1 - d w.2.1, w.2)
  invFun w := (w.1 + d w.2.1, w.2)
  left_inv w := by simp
  right_inv w := by simp

private lemma bent (paid : Paid c R b d g) :
    let r : Reading Ω := wrap (glance c R hb g)
    ∃ s ≤ veil d 0, r.toll s ≤ 2 * log (↑(c.carry * c.carryBound 1) : ℝ) := by
  intro r
  let y w := view c R hb (M := M) (m := m) g w
  have eq (w v) : (r.comap (bend d)).part.same w v ↔ y (bend d w) = y (bend d v) :=
    view_eq ..
  refine ⟨r.comap (bend d), ?_, toll _ _ (e := fun w => y w - y (bend d w)) ?_ ?_⟩
  · intro w v h
    apply (eq ..).mpr
    have t := congrArg Prod.fst ((veil_same ..).mp h)
    exact congrArg (fun t : Tape R n => c.high hb (redVec n (R.row g) ⬝ᵥ t ()))
      t
  · choose z hz small using paid
    have hi := (c.few_high_red hb (T := 1) (f := z) (fun x => by simpa using small x)).comp
      (fun w : Ω => w.2.1)
    have he := (c.fewAdd_high hb).errors (fun w : Ω =>
      redVec n (R.row g) ⬝ᵥ (bend d w).1 ()) (fun w => c.red n (z w.2.1))
    refine (he.add hi).congr fun w => ?_
    simp [y, view, ← hz, bend, dotProduct_sub]
  · intro w v h
    rw [eq, show _ ↔ y w = y v from view_eq ..]
    rw [← sub_eq_zero, sub_eq_sub_iff_sub_eq_sub.mp h, sub_eq_zero]

omit [LengthComplete C] in
public lemma charge [BookAPI] (sp : P.Sparse) (unit : P.rate * log (Nat.card M) = 1)
    (Y : C) (paid : 0 < len C Y → Paid c R b d g) :
    -(len C Y * cost c P.rate) ≤
      pairing (P.book Y (veil d 0).negPoint) (P.book Y (wrap (glance c R hb g)).point) := by
  let r : Reading Ω := wrap (glance c R hb g)
  let B := P.book Y
  let v := B (veil d 0).negPoint
  have e : dist v 0 ^ 2 = len C Y := by
    unfold v B
    rw [Book.dist_zero_sq, veil_energy, book_rate, mul_assoc, unit, mul_one]
  change _ ≤ pairing v (B r.point)
  rcases ((len C).nonneg Y).eq_or_lt with h|h
  · have hv : v = 0 := dist_eq_zero.mp (sq_eq_zero_iff.mp (e.trans h.symm))
    rw [hv, zero_pairing, ← h, zero_mul, neg_zero]
  obtain ⟨s, le, bound⟩ := bent (m := m) hb (paid h)
  let t := 2 * log (↑(c.carry * c.carryBound 1) : ℝ)
  have nn : 0 ≤ t := (r.toll_nonneg s).trans bound
  have rate := P.rate_nonneg
  have dd : dist (B r.point) (B s.point) ^ 2 ≤ len C Y * cost c P.rate ^ 2 := by
    apply (sp Y r s).trans
    rw [book_rate, cost, sq_sqrt (show 0 ≤ 200 * P.rate * (1+t) by positivity)]
    change _ ≤ _ * (_ * (1 + t))
    change _ ≤ t at bound
    linear_combination 200 * len C Y * P.rate * bound
  have q := abs_pairing_sub_le (B r.point) (B s.point) v
  rw [pairing_comm, pairing_comm (B s.point),
    show pairing v (B s.point) = 0 from B.pairing_neg_of_le le, sub_zero] at q
  refine (abs_le.mp (q.trans (le_of_sq_le_sq ?_ (mul_nonneg h.le (sqrt_nonneg _))))).1
  rw [mul_pow, e, mul_pow]
  unfold cost at dd
  linear_combination len C Y * dd

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
