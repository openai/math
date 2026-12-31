module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fabric
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import OAI.NumberTheory.Langlands.GField.Restrict
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds

/-!
# Turns of the folded word

A full turn (one index, all labels) behaves like one full p-digit up
to a charge at depth p^i. This gives a precision bound independent of
the number field even for bands spanning multiple turns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open AinfOrder NumberField

variable {p : ℕ} [Fact p.Prime]

namespace Mesh

/-- Surplus of letters buys depth. One extra contact is free. -/
lemma surplus {T : Type} [CommRing T] [Algebra (AinfC p) T]
    (w v : Multiset T) {d r : ℚ} (hd : 0 ≤ d)
    (h : ∀ x ∈ w, ∀ y ∈ v, y ∈ boxSlice p x d)
    (le : r ≤ ((v.card : ℚ)+1-w.card)*d) :
    v.prod ∈ boxSlice p w.prod r := by
  induction w, v using Quotient.inductionOn₂
  exact boxPair_lower _ _ hd h le

/-- Tags of a full turn. -/
def turn (K : GField) (i : ℤ) : Tags K.G :=
  Finset.univ.val.map (fun g => (i,g))

lemma count_turn (K : GField) (i : ℤ) [DecidableEq (Tag K.G)] (a) :
    (turn K i).count a = if a.1 = i then 1 else 0 := by
  classical
  rcases a with ⟨j,g⟩
  have h : (turn K i).Nodup := Finset.univ.nodup.map (fun _ _ h => congrArg Prod.snd h)
  rw [Multiset.count_eq_of_nodup h]
  simp [turn,eq_comm]

variable {K : GField}

lemma count_turns (is : Multiset ℤ) [DecidableEq (Tag K.G)] (a) :
    (is.bind (turn K)).count a = is.count a.1 := by
  induction is using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.cons_bind, Multiset.count_add, count_turn, ih, Multiset.count_cons]
    simp [add_comm, eq_comm]

lemma twistEmb_bijective (σ : K →+* Cp p) : Function.Bijective (twistEmb σ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · exact fun _ _ h => DFunLike.ext _ _ (fun x => σ.injective (DFunLike.congr_fun h x))
  · rw [Embeddings.card, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

variable (σ : K →+* Cp p)

lemma word_bind {α : Type} (s : Multiset α) (f : α → Tags K.G) :
    word σ (s.bind f) 0 = (s.map (fun i => word σ (f i) 0)).prod := by
  simp [word, Multiset.map_bind, Multiset.prod_bind]

variable [BoxBranchAPI]

lemma turn_assoc (i : ℤ) :
    Associated (word σ (turn K i) 0)
      (p - boxScale p (AinfOrder p K) ((p:ℚ)^i)) := by
  have h : word σ (turn K i) 0 = ∏ τ : K →+* Cp p, branch p τ (-i) := by
    rw [word, turn, pow_zero, mul_one, Multiset.map_map]
    exact Fintype.prod_bijective _ (twistEmb_bijective σ)
      (fun g => letter σ (i,g)) (fun τ => branch p τ (-i)) (fun _ => rfl)
  rw [h]
  simpa only [neg_neg] using BoxBranchAPI.product p K (-i)

lemma p_mem_turn (i : ℤ) :
    (p : AinfOrder p K) ∈ boxSlice p (word σ (turn K i) 0) ((p:ℚ)^i) :=
  let I := boxSlice p (word σ (turn K i) 0) ((p:ℚ)^i)
  (I.sub_mem_iff_left (boxSlice_scale p _ _)).mp
    (I.mem_of_dvd (turn_assoc σ i).dvd (boxSlice_left p _ _))

lemma pack_mem (is : Multiset ℤ) {i : ℤ} (lo : ∀ j ∈ is, i ≤ j) (k : ℕ) :
    (p : AinfOrder p K)^(is.card+k) ∈
      boxSlice p (word σ (is.bind (turn K)) 0) ((k+1)*((p:ℚ)^i)) := by
  have hp : 1 < (p:ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [word_bind, ← Multiset.prod_replicate]
  apply surplus _ _ (zpow_pos (zero_lt_one.trans hp) i).le
  · intro x hx y hy
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hx
    obtain rfl := Multiset.eq_of_mem_replicate hy
    exact boxSlice_mono p dvd_rfl (zpow_right_mono₀ hp.le (lo j hj)) (p_mem_turn σ j)
  · rw [Multiset.card_replicate, Multiset.card_map, Nat.cast_add]
    exact le_of_eq (by ring)


variable {J : Band K.G} {b : ℕ}

lemma stamp_mem (hs : J.span ≤ b * L p) (n k : ℕ)
    {s} (hshell : s ∈ shell p)
    {a} (ha : a ∈ stamp p J n s) (low : ∀ c ∈ stamp p J n s, a.1 ≤ c.1) :
    (p : AinfOrder p K)^(b*n+k) ∈
      boxSlice p (word σ (stamp p J n s) 0) ((k+1)*((p:ℚ)^a.1)) := by
  classical
  let S := Finset.Ico a.1 (a.1+b)
  have le : stamp p J n s ≤ (n • S.val).bind (turn K) := by
    rw [Multiset.le_iff_count]
    intro c
    by_cases hc : c ∈ stamp p J n s
    · have hl : J.left ≤ s+a.1*L p := (J.le_hull ((mem_stamp J n hshell _).mp ha).1).1
      have cm := ((mem_stamp J n hshell _).mp hc).1
      have hu : s+c.1*L p < J.right := (J.le_hull cm).2
      have hlt : c.1 < a.1+b := by
        have : (c.1:ℝ) < (a.1:ℝ)+b := by
          rw [← mul_lt_mul_iff_left₀ (L_pos p)]
          unfold Band.span at hs
          linarith
        exact_mod_cast this
      have hin : c.1 ∈ S.val := Finset.mem_Ico.mpr ⟨low c hc,hlt⟩
      rw [count_turns, Multiset.count_nsmul, Multiset.count_eq_of_nodup S.nodup,
        ite_eq_left hin, count_stamp _ _ hshell, ite_eq_left cm, mul_one]
    · simp [Multiset.count_eq_zero.mpr hc]
  have card : (n • S.val).card = b*n := by
    rw [Multiset.card_nsmul, ← Finset.card_def, Int.card_Ico]
    simp [mul_comm]
  rw [← card]
  apply boxSlice_mono p (Reed.word_dvd σ le le_rfl) le_rfl
  exact pack_mem σ _ (fun _ hj =>
    (Finset.mem_Ico.mp (Multiset.mem_of_mem_nsmul hj)).1) _

end Mesh

namespace Reed

open ArithmeticIntersections

open Mesh Analysis.Langlands.Square MT MeasureTheory Vox
open scoped Echo.Console

variable {K : GField} {B : Bank} {mode : Mode} {O : Optic B p mode}
variable (R : Reed O) [Echo.Console B]

lemma fits_p {f : Image} {x : AinfOrder p K} {n : ℕ}
    (h : (p : AinfOrder p K)^n ∈ (R.slot K f x).ann) :
    (R.listenAt K x f).Fits (digit K p n) := by
  refine R.listen_fits (digit_surjective K p _) ?_
  intro a ha
  refine Ideal.mem_of_dvd _ ?_ h
  change OKMod.mk K (digitMod p n) a = 0 at ha
  have d := map_dvd (algebraMap (𝓞 K) (AinfOrder p K))
    (OKMod.mk_eq_zero.mp ha)
  simpa [digitMod,mic] using d

variable [BoxBranchAPI] (σ : K →+* Cp p)

lemma fits_stamp {J : Band K.G} {b : ℕ} (hJ : J.span ≤ b * L p)
    (n k : ℕ) {t : ℝ} (cost : mode = .base → t ≤ (k+1 : ℝ) * L p * Real.exp J.left)
    {s : Cut} (m : MeasurableSet s) :
    (R.mosaic σ (stamp p J n) 0 s t (shell p)).Fits (digit K p (b*n+k)) := by
  classical
  refine R.mosaic_fits σ (stamp p J n) 0 (all p) m (digit_surjective K p _) ?_
  intro I i _ x hx fl
  have hf := i.strip m t
  apply R.fits_p
  by_cases hem : stamp p J n x = 0
  · rw [hem, word, Multiset.map_zero, Multiset.prod_zero, pow_zero, mul_one,
      R.slot_one K hf, mem_ann, act_bot]
  obtain ⟨a,ha,lo⟩ : ∃ a ∈ stamp p J n x, ∀ c ∈ stamp p J n x, a.1 ≤ c.1 := by
    obtain ⟨a,ha,lo⟩ := (stamp p J n x).toFinset.exists_min_image Prod.fst (by simpa)
    exact ⟨a, Multiset.mem_toFinset.mp ha, fun _ h => lo _ (Multiset.mem_toFinset.mpr h)⟩
  refine R.slice_ann hf (play_word σ _ 0) ?_ (stamp_mem σ hJ n k (i.sub hx) ha lo)
  have hp := L_pos p
  have hpr : 0 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨by positivity, fun e => ?_⟩
  let z := J.left - a.1 * L p
  push_cast
  have _ := Mesh.pos p
  refine Slots.energyLE_plate (a:=z) (by positivity) ?_ ?_
  · intro y hy
    refine sub_le_iff_le_add.mpr ?_
    have hmem := ((mem_stamp J n (i.sub hy) a).mp (fl hx hy ▸ ha)).1
    exact (J.le_hull hmem).1
  · refine (cost e).trans_eq ?_
    have hz : J.left = rise p z a.1 := (sub_add_cancel ..).symm
    rw [hz, exp_rise]
    ring

end Reed

/-!
## Through finite Galois extensions

At a tag lift the branch equation as product of all its extensions; this
implements a full local refinement of layouts. We need only the inclusion
of readings on restriction, also after pre-multiplying by an arbitrary
integer of the extension.
-/

namespace Mesh

open GField
open scoped Classical

variable {K E : GField} (h : K ≤ E)

def restrictTag (b : Tag E.G) : Tag K.G := (b.1, res h b.2)

def fan (a : Tag K.G) : Tags E.G :=
  Finset.univ.val.map (fun g : {g : E.G // res h g = a.2} => (a.1,g.val))

lemma mem_fan {a b} : b ∈ fan h a ↔ restrictTag h b = a := by
  rcases a with ⟨i,r⟩
  rcases b with ⟨j,s⟩
  simp [fan, restrictTag]
  grind

lemma count_fan [DecidableEq (Tag E.G)] [DecidableEq (Tag K.G)] (a b) :
    (fan h a).count b = if restrictTag h b = a then 1 else 0 := by
  have nd : (fan h a).Nodup :=
    Finset.univ.nodup.map (fun _ _ e => Subtype.ext (Prod.mk.inj e).2)
  rw [Multiset.count_eq_of_nodup nd]
  simp [mem_fan]

lemma count_fans [DecidableEq (Tag E.G)] [DecidableEq (Tag K.G)] (w : Tags K.G) (b) :
    (w.bind (fan h)).count b = w.count (restrictTag h b) := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih => simp [ih, count_fan, Multiset.count_cons, eq_comm, add_comm]

lemma sketch_comap (p : ℕ) [Fact p.Prime] (x : StepProfile K.G) (N)
    {s} (hs : s ∈ shell p) :
    sketch p (x.comap (res h)) N s = (sketch p x N s).bind (fan h) := by
  ext b
  rw [count_fans, count_sketch _ _ hs, count_sketch _ _ hs]
  rfl

variable [BoxBranchAPI] (σ : K →+* Cp p) (τ : E →+* Cp p)
  (he : τ.comp (incl h) = σ)

include he

lemma word_fan (a : Tag K.G) :
    word τ (fan h a) 0 ∣ AinfOrder.map p (incl h) (letter σ a) := by
  have c (g : E.G) : (twistEmb τ g).comp (incl h) = twistEmb σ (res h g) :=
    DFunLike.ext _ _ fun x => by
      rw [← he]
      change τ (g (incl h x)) = τ (incl h (res h g x))
      rw [incl_res]
  let q (g : {g : E.G // res h g = a.2}) :
      {v : E →+* Cp p // v.comp (incl h) = twistEmb σ a.2} :=
    ⟨twistEmb τ g.1, (c _).trans (congrArg _ g.2)⟩
  have hq : Function.Bijective q := by
    constructor
    · exact fun _ _ e => Subtype.ext ((twistEmb_bijective τ).1 (congrArg Subtype.val e))
    · rintro ⟨v,hv⟩
      obtain ⟨g,rfl⟩ := (twistEmb_bijective τ).2 v
      exact ⟨⟨g,(twistEmb_bijective σ).1 ((c g).symm.trans hv)⟩, rfl⟩
  apply dvd_trans _ (BoxBranchAPI.extension (incl h) (twistEmb σ a.2) (-a.1)).dvd
  rw [word, fan, pow_zero, mul_one, Multiset.map_map]
  exact dvd_of_eq (Fintype.prod_bijective q hq
    (fun g => letter τ (a.1,g.val)) (fun v => branch p v.val (-a.1)) (fun _ => rfl))

lemma word_fans (w : Tags K.G) (d) :
    word τ (w.bind (fan h)) d ∣ AinfOrder.map p (incl h) (word σ w d) := by
  induction w using Multiset.induction_on with
  | empty => simp [word]
  | cons a w ih =>
    rw [Multiset.cons_bind, Reed.word_cons, map_mul]
    convert mul_dvd_mul (word_fan h σ τ he a) ih using 1
    rw [← Reed.word_add, zero_add]

end Mesh

namespace Reed

open Mesh Analysis.Langlands.Square MT MeasureTheory GField
open scoped Echo.Console

variable {K E : GField} {B : Bank} {mode : Mode} {O : Optic B p mode}
variable (R : Reed O) [Echo.Console B] [BoxBranchAPI]

lemma mosaic_through (h : K ≤ E) {σ : K →+* Cp p} {τ : E →+* Cp p}
    (he : τ.comp (incl h) = σ)
    (x : StepProfile K.G) (N d) {s : Cut} (m : MeasurableSet s) (t) (a : 𝓞 E) :
    (R.mosaic τ (sketch p (x.comap (res h)) N) d s t (shell p)).pull
      ((AddMonoidHom.mulLeft a).comp (RingOfIntegers.mapRingHom (incl h)).toAddMonoidHom)
      ≤ R.mosaic σ (sketch p x N) d s t (shell p) := by
  rw [Echo.pull_comp]
  refine (Echo.pull_mono _ (R.mosaic_stable τ _ _ (all p) m t a)).trans ?_
  refine (R.fabric τ _ _ m t).pull_local
    ((sketch p x N).pair (sketch p (x.comap (res h)) N)) (all p) ?_
  intro U i sub b hb l
  refine le_trans ?_ ((R.fabric σ _ _ m t).mono i (all p) sub)
  rw [R.mosaic_flat τ _ _ hb l.right, R.mosaic_flat σ _ _ hb l.left,
    sketch_comap h p x N (sub hb)]
  exact R.extension_le (incl h) (i.strip m t) (play_word σ _ _) (play_word τ _ _)
    (word_fans h σ τ he _ _)

local notation "Q" => (⊥ : GField)

omit [BoxBranchAPI] in
lemma base_int (x : 𝓞 Q) : ∃ n : ℤ, (n : 𝓞 Q) = x :=
  let e : 𝓞 Q ≃+* ℤ :=
    (RingOfIntegers.mapRingEquiv LField.botEquiv).trans Rat.ringOfIntegersEquiv
  ⟨e x, e.injective (by simp)⟩

omit [BoxBranchAPI] in
lemma base_unique (σ τ : Q →+* Cp p) : σ = τ := by
  let e : Q ≃+* ℚ := LField.botEquiv
  have h : σ.comp e.symm.toRingHom = τ.comp e.symm.toRingHom := Subsingleton.elim _ _
  apply DFunLike.ext
  intro x
  obtain ⟨q,rfl⟩ := e.symm.surjective x
  exact DFunLike.congr_fun h q

lemma overRat : R.jets.OverRat := by
  intro K σ τ a l u s n t
  have h : Q ≤ K := bot_le
  have e : a = (AddMonoidHom.mulLeft (a 1)).comp
      (RingOfIntegers.mapRingHom (incl h)).toAddMonoidHom := by
    apply DFunLike.ext
    intro x
    obtain ⟨k,rfl⟩ := base_int x
    simpa [mul_comm] using map_zsmul a k 1
  rw [e]
  exact R.mosaic_through h (base_unique (σ.comp (incl h)) τ)
    ((Band.Ico l u).profile n) 1 0 (measurableSet_toMeasurable ω s) t _

end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy
