module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Hop
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Away
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortInside
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Exact thermal march

Cooling a word; each segment uses hot increments reporting one
letter masked additively by fresh symbols. The ending state is zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Lab Port


variable {n : ℕ} (D : Fin n → Alphabet)

def alive (t : Fin (n+1)) : Set (Fin n) := {i | t ≤ i.castSucc}

def rest (t : Fin (n+1)) : Port (fpi (fun i : alive t => D i)) (fpi D) :=
  slots D (alive t)

lemma rest_apart (i : Fin n) : (rest D i.succ).Apart (coord D i) := by
  have h : Disjoint (alive i.succ) {i} := by
    rw [Set.disjoint_singleton_right]; exact (show i.castSucc < i.succ from Fin.castSucc_lt_succ).not_ge
  exact Inside.apart ⟨.refl _,rfl⟩ (inside_coord (Set.mem_singleton _)) h

lemma rest_orbit_zero (x y : fpi D) : (rest D 0).Orbit x y := by
  apply funext; intro i
  rw [rest, put_slots_in _ (show i ∈ alive 0 from Fin.zero_le _), get_slots]

lemma rest_orbit (i : Fin n) (x y : fpi D) :
    (rest D i.castSucc).Orbit x y ↔ (rest_apart D i).pair.Orbit x y := by
  unfold Orbit
  refine eq_iff_eq_cancel_right.mpr ?_
  simp only [Apart.put_pair, Apart.get_pair]
  funext j
  unfold rest
  rcases lt_trichotomy j i with lt|rfl|gt
  · have h : j ∉ alive i.castSucc := by change ¬ i.val ≤ j.val; omega
    have g : j ∉ alive i.succ := by change ¬ i.val + 1 ≤ j.val; omega
    rw [put_slots_out _ h,put_slots_out _ g,put_coord_of_ne _ lt.ne]
  · rw [put_slots_in _ (show j ∈ alive j.castSucc from le_refl j.castSucc),get_slots,
        put_slots_out _ (show j ∉ alive j.succ from (show j.castSucc < j.succ from Fin.castSucc_lt_succ).not_ge),
        put_coord_self,get_coord]
  · have h : j ∈ alive i.castSucc := by change i.val ≤ j.val; omega
    have g : j ∈ alive i.succ := by change i.val + 1 ≤ j.val; omega
    rw [put_slots_in _ h,get_slots,put_slots_in _ g,get_slots]

lemma singleton_last : Subsingleton (fpi (fun i : alive (Fin.last n) => D i)) := by
  refine ⟨fun a b => funext ?_⟩
  rintro ⟨i,hi⟩; change n ≤ i.val at hi; omega

variable {A : Alphabet} {S : Static} {C : Climate S}
    (h : C.Valid) (X : Screen S) (p : Port (fpi D) A) {t : ℝ} (ht : 0 ≤ t)

include h ht

lemma rest_start :
    C.tag ((rest D 0).trans p) (-t) = C.tag p (-t) :=
  h.tag_eq_cold (neg_nonpos.mpr ht) (fun a b => by rw [orbit_trans, and_iff_left (rest_orbit_zero ..)])

omit ht in
lemma rest_end : C.tag ((rest D (Fin.last n)).trans p) (-t) = 0 := by
  have := singleton_last D
  rw [← dist_eq_zero, ← h.tag_zero ((rest D (Fin.last n)).trans p), h.dist_tag]
  simp [Nat.card_unique]

lemma rest_split (i : Fin n) :
    C.tag ((rest D i.castSucc).trans p) (-t) =
    C.tag ((rest D i.succ).trans p) (-t) + C.tag ((coord D i).trans p) (-t) := by
  rw [Climate.tag_trans, Climate.tag_trans, Climate.tag_trans,
    ← Rack.run_add, ← h.tag_joint (rest_apart D i)]
  congr 1
  exact h.tag_eq_cold (neg_nonpos.mpr ht) (rest_orbit D i)

lemma rest_step (i : Fin n) (f : Port (D i) A) {M : Alphabet}
    {mask : Port M A} (hp : mask.Apart p)
    (spin : Shift M (D i))
    (get : ∀ x, f.get x = spin (mask.get x) ((p.get x) i)) :
    X.play (C.tag ((rest D i.castSucc).trans p) (-t)) + X.play (C.tag f t) =
    X.play (C.tag ((rest D i.succ).trans p) (-t)) := by
  let u := (coord D i).trans p
  let v := (rest D i.succ).trans p
  let z := mounted (hp.pre_right (coord D i)) spin
  have uv := (rest_apart D i).post p
  have vz : v.Apart z := (mounted_apart _ _ (hp.pre_right _) uv.symm).symm
  have cold : C.tag u (-t) = C.tag z (-t) :=
    (h.tag_eq_cold (neg_nonpos.mpr ht) (mounted_orbit _ _)).symm
  have hot : C.tag f t = C.tag z t :=
    h.tag_eq_hot ht (fun x y => by rw [get,get]; rfl)
  rw [rest_split D h p ht, cold, hot, ← h.tag_joint vz, ← X.play_add]
  have e := h.tag_cancel_joint vz (-t); rw [neg_neg] at e; rw [← e]

omit ht in
lemma rest_bound (j : Fin (n+1)) :
    dist (X.play (C.tag ((rest D j).trans p) (-t))) 0 ≤
      dist (X.play (C.tag p (-t))) 0 := by
  rw [← X.play_zero, Screen.dist_play, Screen.dist_play]
  rw [show 0 = C.tag ((rest D j).trans p) 0 from (h.tag_zero _).symm]
  rw [h.dist_tag,h.tag_zero, ← h.tag_zero p,h.dist_tag]
  have nn := X.rank_nonneg
  gcongr
  · exact_mod_cast Nat.card_pos
  · apply Nat.card_le_card_of_surjective (rest D j).get
    exact fun x => ⟨_,(rest D j).get_put (Classical.ofNonempty) x⟩

omit h ht in
/-- A hot reading accessed by the i-th segment: it reports the i-th
digit after permutation by a mask. -/
def Reveals (i : Fin n) (f : Port (D i) A) : Prop :=
  ∃ M, ∃ mask : Port M A, mask.Apart p ∧
    ∃ s : Shift M (D i), ∀ x, f.get x = s (mask.get x) (p.get x i)

variable {k : ℕ} [NeZero k]
  (s : Fin n → Fin k → X.Flag A)
  (read : ∀ i j, ∃ f, Reveals D p i f ∧ s i j = X.play (C.tag f t))

include read

omit [NeZero k] in
private lemma exact_segment (i : Fin n) (j : Fin k) :
    X.play (C.tag ((rest D i.castSucc).trans p) (-t)) + s i j =
    X.play (C.tag ((rest D i.succ).trans p) (-t)) := by
  obtain ⟨f,⟨_,_,hp,_,g⟩,e⟩ := read i j
  rw [e]
  exact rest_step D h X p ht i f hp _ g

lemma thermal_march (i : Fin (n+1)) :
    march (X.play (C.tag p (-t))) s i =
    X.play (C.tag ((rest D i).trans p) (-t)) := by
  induction i using Fin.induction with
  | zero => rw [march_zero, rest_start D h p ht]
  | succ i ih =>
    rw [march_step,ih]
    exact (hop_exact _ _ _ (exact_segment D h X p ht s read i)).1

lemma thaw_final (x : X.Flag A) :
    dist (march x s (Fin.last n)) 0 ≤ dist x (X.play (C.tag p (-t))) := by
  have e := march_dist x (X.play (C.tag p (-t))) s (Fin.last n)
  rwa [thermal_march D h X p ht s read, rest_end D h, X.play_zero] at e

lemma thaw_bounded (x : X.Flag A) (i : Fin n) (j : Fin (k+1)) :
    let z := X.play (C.tag p (-t))
    dist (hop (march x s i.castSucc) (s i) j) 0 ≤ dist x z + dist z 0 := by
  intro z
  apply le_trans (dist_triangle _ (hop (march z s i.castSucc) (s i) j) _)
  apply add_le_add ((hop_dist ..).trans (march_dist ..))
  dsimp [z]
  rw [thermal_march D h X p ht s read]
  exact (hop_exact _ _ _ (exact_segment D h X p ht s read i)).2
    (rest_bound D h X p _) (rest_bound D h X p _) _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
