module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Tilt
public import OAI.NumberTheory.Transcendence.Tensor.Robust.TwirlSpec
import OAI.NumberTheory.Transcendence.Tensor.Robust.Twirl

/-!
# Trimming to triangles, retaining noisy operation

We reduce the target to a binary Book of triangles (Tilt). Moreover,
by a *signed local integral map* we can do so preserving relative
Frobenius approximation.

1. Trim alphabets. An average over shifts of each alphabet shows
   some choice preserves approximation.
2. Push forward from the larger labels to the triangles (which may
   mean contracting legs we drop). Before doing so, apply a binary
   Twirl; by orthogonality there's no energy loss on average.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo


namespace Shape

open Robust (Book Noisy energy)

variable {p : Levels} {s : Shape p}

@[expose] public section

/-- Signed linear transformation. -/
structure Trim (s : Shape p) (b : Book) where
  coeff : b.Index → s.Entry → ℤ
  small : ∀ y x, |coeff y x| ≤ 1

def Trim.act {b : Book} (t : s.Trim b) {R : Type} [CommRing R]
    (u : s.Entry → R) (y : b.Index) : R :=
  ∑ x, t.coeff y x * u x

structure Trim.Valid {b : Book} (t : s.Trim b) (m : ℕ) (z : s.Raw → ℂ) : Prop where
  mono {u q} : TP s.layout u q → TP b.layout (t.act u) q
  noisy : Noisy b (t.act (produce z))
  card : Nat.card b.Index ≤ p.D m ^ 3
  score : s.benchmark ≤ b.cost

end

namespace Shrink

/-! First trim alphabets. -/

abbrev Grid (s : Shape p) := ∀ I, Leg I → s.Binary I
abbrev Word (s : Shape p) := ∀ I, s.Binary I

def line (s : Shape p) : AddSubgroup (Grid s) where
  carrier := {e | ∀ I i j, e I i = e I j}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb I i j := congrArg₂ (· + ·) (ha I i j) (hb I i j)
  neg_mem' ha I i j := congrArg (-·) (ha I i j)

local instance (s : Shape p) (I) : NeZero (s.alphabet I) := ⟨(s.alphabet_pos I).ne'⟩

def alph (s : Shape p) (I) : s.Binary I ↪ s.Symbol I :=
  (Function.Embedding.nonempty_of_card_le (s.binary_card I)).some

def load (a : s.Assignment) (e : Grid s) : s.Entry :=
  fun I i => alph s I (e I i) + a I

lemma load_local (a : s.Assignment) :
    (distribution p s.Binary).Local s.layout (load a) :=
  fun _ _ _ h I i hi => congrArg (fun x => alph s I x + a I) (h I i hi)

lemma load_injective (a : s.Assignment) : Function.Injective (load a) :=
  fun _ _ h => funext fun I => funext fun i =>
    (alph s I).injective (add_right_cancel (congrFun (congrFun h I) i))

open Robust (ind)
open scoped Classical

lemma load_Y (a : s.Assignment) :
    s.Y ∘ load a = fun e => ind (e ∈ line s) := by
  funext e
  rw [Function.comp_apply, Y, Finset.prod_boole, ind]
  have h : e ∈ line s ↔ ∀ I i j, e I i = e I j := Iff.rfl
  simp [load,h]

/-- An input cell along with shifts is determined by the shifted cell
and one symbol per label (the latter priced by card Word). -/
def key (x : s.Assignment × Grid s) : Word s × s.Entry :=
  (fun I => x.2 I (Classical.arbitrary _), load x.1 x.2)

lemma key_injective : Function.Injective (key (s := s)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ e
  have h : load a x = load b y := congrArg Prod.snd e
  have hab : a = b := by
    funext I
    have l : x I (Classical.arbitrary _) = y I (Classical.arbitrary _) :=
      congrFun (congrArg Prod.fst e) I
    have := congrFun (congrFun h I) (Classical.arbitrary _)
    rw [load,load,l] at this
    exact add_left_cancel this
  subst b
  exact Prod.ext rfl (load_injective a h)

lemma good_shift (U : s.Entry → ℂ) (h : 4 * energy U ≤ Fintype.card s.Assignment) :
    ∃ a, 4 * energy (U ∘ load a) ≤ Fintype.card (Word s) := by
  by_contra! hall
  have upper : ∑ a, energy (U ∘ load a) ≤ (Fintype.card (Word s) : ℝ) * energy U := by
    calc
      _ ≤ ∑ p : Word s × s.Entry, ‖U p.2‖ ^ 2 := by
        unfold energy
        rw [← Fintype.sum_prod_type']
        refine le_trans (Finset.sum_image (f := fun p => ‖U p.2‖ ^ 2)
          key_injective.injOn).symm.le ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        change ∑ _ : Word s, energy U = _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hall a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at low
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card (Word s)))]


/-! ## Pushing after twirling -/

section

open Robust.Twirl
open scoped BigOperators ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

def push (f : X → Y) (U : X → ℂ) (y : Y) := ∑ x with f x = y, U x

lemma push_tp {L : Layout Plane X} {M : Layout Plane Y} {f}
    (hf : L.Local M f) {U q} (h : TP L U q) : TP M (push f U) q := by
  refine h.res ((Layout.res_iff ..).mpr ⟨_, Layout.pure_eq (hf.comp (L.local_fst M))
    (L.local_snd M), ?_⟩)
  simp [push, Finset.sum_filter]

variable [AddCommGroup X]


lemma some_push (H : AddSubgroup X) (f : X → Y)
    (hf : ∀ x y, f x = f y → x - y ∈ H → x = y) (U : X → ℂ) :
    ∃ a, energy (push f (run H a U)) ≤ energy U := by
  have h :
      𝔼 a, energy (push f (run H a U)) = 𝔼 a, energy (run H a U) := by
    unfold energy push
    simp_rw [← Finset.sum_fiberwise Finset.univ f]
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, map_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx =>
      Finset.sum_eq_single_of_mem x hx (fun z hz hzx => cross H U ?_)
    exact hzx ∘ hf z x ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hx).2.symm)
  simp_rw [energy_run, Fintype.expect_const] at h
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h.le
  exact ⟨a,ha⟩

variable {Z : Type} [Fintype Z]

omit [Fintype Y] in
lemma signed_push {L : Layout Plane X} (hb : Robust.Binary L)
    (H : AddSubgroup X) (a : Seed H) (f : X → Y) (g : X → Z) (hg : Function.Injective g) :
    ∃ c : Y → Z → ℤ, (∀ y z, |c y z| ≤ 1) ∧
      ∀ U : Z → ℂ, ∀ y,
        ∑ z, c y z * U z = push f (run H a (U ∘ g)) y := by
  have ph x : ∃ i : ℤ, |i| ≤ 1 ∧ (i : ℂ) = phase H a x := by
    rcases hb.sign (phase H a) x with h|h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h]⟩
  choose i hi he using ph
  let k (y : Y) (x : X) := if f x = y then i x else 0
  let u x := g (x + a.1.val)
  have hu : Function.Injective u := fun _ _ e => add_right_cancel (hg e)
  let c y z := if z ∈ Set.range u then k y (Function.invFun u z) else 0
  have hc y x : c y (u x) = k y x := by
    unfold c
    rw [ite_eq_left (Set.mem_range_self _), Function.leftInverse_invFun hu x]
  refine ⟨c, ?_, ?_⟩
  · intro y z
    unfold c k
    split
    · split
      · exact hi _
      · simp
    · simp

  · intro U y
    unfold push
    rw [Finset.sum_filter]
    refine (Fintype.sum_of_injective _ hu _ _ ?_ ?_).symm
    · intro z hz
      unfold c
      rw [ite_eq_right hz]
      simp
    · intro x
      rw [hc]
      unfold k
      split
      · rw [he, mul_comm]; rfl
      · simp

end

/-! ## The map from grid to book -/

lemma binary (s : Shape p) : Robust.Binary (distribution p s.Binary) where
  double _ := funext fun _ => funext fun _ => Binary.double _
  translate x _ _ _ h I i hi := congrArg (· + x I i) (h I i hi)

variable (t : Triples)

def pick (e : Grid s) : (s.book t).Index :=
  fun I => (e I (t.x I), e I (t.y I), e I (t.z I))

lemma pick_local (s : Shape p) :
    (distribution p s.Binary).Local (s.book t).layout (pick t) :=
  fun _ _ _ h I => ⟨h I _, h I _, h I _⟩

lemma pick_separates (x y : Grid s) (h : pick t x = pick t y)
    (d : x - y ∈ line s) : x = y := by
  funext I i
  have e : x I (t.x I) = y I (t.x I) := congrArg Prod.fst (congrFun h I)
  exact sub_eq_zero.mp ((d I i (t.x I)).trans (sub_eq_zero.mpr e))


lemma target (s : Shape p) :
    push (pick t) (fun e => ind (e ∈ line s)) = (s.book t).tensor := by
  funext y
  let rep : Grid s := fun I _ => (y I).1
  have hr : rep ∈ line s := fun _ _ _ => rfl
  rw [push, Finset.sum_filter, Finset.sum_eq_single_of_mem rep (Finset.mem_univ _)]
  · rw [ind, ite_eq_left hr]
    simp only [Robust.Book.tensor, tpi_apply, Robust.Label.tensor, triple,
      Finset.prod_boole, Finset.mem_univ, forall_const]
    have e : pick t rep = y ↔ ∀ I, (y I).1 = (y I).2.1 ∧ (y I).1 = (y I).2.2 := by
      rw [funext_iff]
      exact forall_congr' fun I => by
        rw [Prod.ext_iff, Prod.ext_iff]
        exact and_iff_right rfl
    simp only [e]
  · intro x _ hx
    split
    · rename_i hxy
      rw [ind, ite_eq_right]
      exact fun h => hx (funext fun I => funext fun i =>
        (h I i (t.x I)).trans (congrArg Prod.fst (congrFun hxy I)))
    · rfl

set_option backward.isDefEq.respectTransparency false in
lemma energy_target (s : Shape p) :
    Fintype.card (Word s) ≤ energy (s.book t).tensor := by
  let f (a : Word s) : (s.book t).Index := fun I => (a I, a I, a I)
  have hi : Function.Injective f :=
    fun _ _ h => funext fun I => congrArg Prod.fst (congrFun h I)
  have he a : (s.book t).tensor (f a) = 1 := by
    simp [Robust.Book.tensor, Robust.Label.tensor, triple, f]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image f)) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_image hi.injOn]
  simp_rw [he, norm_one, one_pow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Shrink

open _root_.OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Shrink Robust.Twirl
open scoped Classical

public lemma Productive.trim {m} {z : s.Raw → ℂ} (hz : Productive z) (h : s.Bounds m) :
    ∃ (b : Book) (r : s.Trim b), r.Valid m z := by
  obtain ⟨t, ht⟩ := hz.book h
  obtain ⟨d, hd⟩ := good_shift (produce z - s.Y) (by
    rw [← sq_Y, ← neg_sub s.Y, Robust.energy_neg]
    exact hz)
  obtain ⟨a, ha⟩ := some_push (line s) (pick t) (pick_separates t)
    ((produce z - s.Y) ∘ load d)
  obtain ⟨c, hc, eq⟩ := signed_push (binary s) (line s) a (pick t) (load d) (load_injective d)
  let r : s.Trim (s.book t) := ⟨c,hc⟩
  have he (U) : r.act U = push (pick t) (run (line s) a (U ∘ load d)) := funext (eq U)
  refine ⟨_, r, ?_, ⟨fun _ => Binary.double, h.book_width t, ?_⟩, h.book_card t, ht⟩
  · intro u q hu
    rw [he]
    exact push_tp (pick_local t s)
      (Robust.Twirl.tp _ (binary s) a (hu.pull (load_local d)))
  · change 4 * energy (r.act (produce z) - (s.book t).tensor) ≤ energy (s.book t).tensor
    have hy : r.act s.Y = (s.book t).tensor := by
      rw [he, load_Y, run_ind, target]
    have hdiff : r.act (produce z) - (s.book t).tensor = r.act (produce z - s.Y) := by
      funext
      rw [← hy]
      simp only [Pi.sub_apply, Trim.act, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, he]
    exact (mul_le_mul_of_nonneg_left ha (by norm_num)).trans (hd.trans (energy_target t s))

end Shape
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
