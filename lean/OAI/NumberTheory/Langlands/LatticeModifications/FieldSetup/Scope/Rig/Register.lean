module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

/-!
# Digital registers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Classical
open TurnPlan

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

abbrev Tuple := TurnPlan.Tuple a.Pitch

variable {a}

def atPitch (d : a.Tuple) (i : a.Key) (j : Fin (a.width i)) : ℝ := d (some ⟨i,j⟩)

/-- All digits deep enough for the F-return to disappear at t; outside the distinguished axis
all digits are t. -/
structure Mono (t : ℝ) (i : a.Key) (d : a.Tuple) : Prop where
  pos : 0 < t
  lower : ∀ n, t / p.val ≤ d n
  upper : ∀ n, d n ≤ t
  away : ∀ k ≠ i, ∀ j, atPitch d k j = t

lemma Mono.deep {t i} {d : a.Tuple} (h : Mono t i d) : Pos d :=
  fun n => (safe_pos p h.pos).trans_le (h.lower n)

namespace Chroma

variable (c : a.Chroma)

def base (i : a.Key) : WI p :=
  if a.brightKey i then p.val else c.β.α

/-- Digit vector to tinct coordinates. -/
def pack {A : Type} [CommRing A] (φ : WI p →+* A) (x : a.Pitch → A)
    (i : a.Key) : A :=
  ∑ j : Fin (a.width i), φ (c.base i) ^ j.val * x ⟨i,j⟩

abbrev bundle := c.pack (RingHom.id _)

lemma pack_mem {A : Type} [CommRing A] (φ : WI p →+* A) {x : a.Pitch → A} {I : Ideal A}
    (h : ∀ n, x n ∈ I) (i) : c.pack φ x i ∈ I :=
  sum_mem fun _ _ => Ideal.mul_mem_left _ _ (h _)

lemma map_pack {A B : Type} [CommRing A] [CommRing B] (φ : WI p →+* A) (f : A →+* B) (x) :
    f ∘ c.pack φ x = c.pack (f.comp φ) (f ∘ x) := by
  funext i
  simp [Function.comp,pack]

def register (d : a.Tuple) (i : a.Key) : Ideal (WI p) where
  carrier := {x | ∃ y : Fin (a.width i) → WI p, (∀ j, y j ∈ iDep p (atPitch d i j)) ∧
    x = ∑ j, c.base i ^ j.val * y j}
  zero_mem' := ⟨0,fun _ => zero_mem _,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,fun j => add_mem (hx j) (hy j),by simp [mul_add,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    refine ⟨fun j => a * x j,fun j => Ideal.mul_mem_left _ _ (hx j),?_⟩
    rw [smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

def In (d : a.Tuple) (x : a.Key → WI p) : Prop := ∀ i, x i ∈ c.register d i

variable {d e : a.Tuple} {i : a.Key} {x : a.Key → WI p} {t : ℝ}

lemma in_zero (d : a.Tuple) : c.In d 0 := fun _ => zero_mem _

lemma digit (j : Fin (a.width i)) {v : WI p} (hv : v ∈ iDep p (atPitch d i j)) :
    c.base i ^ j.val * v ∈ c.register d i := by
  refine ⟨fun m => if m = j then v else 0,fun m => ?_,?_⟩
  · by_cases h : m = j
    · subst m; simpa using hv
    · simp [h]
  · simp

lemma digit_zero (hv : atPitch d i ⟨0,a.width_pos i⟩ ≤ t) :
    iDep p t ≤ c.register d i := by
  intro _ hx
  simpa using c.digit _ (Tags.integralDepth_antitone hv hx)

lemma register_le (h : ∀ j, t ≤ atPitch d i j) :
    c.register d i ≤ iDep p t := by
  rintro _ ⟨x,hx,rfl⟩
  exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Tags.integralDepth_antitone (h j) (hx j))

lemma register_anti (h : ∀ j, atPitch d i j ≤ atPitch e i j) :
    c.register e i ≤ c.register d i := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,fun j => Tags.integralDepth_antitone (h j) (hx j),rfl⟩

lemma in_bundle {v} (h : ∀ j, v j ∈ iDep p (d (some j))) : c.In d (c.bundle v) :=
  fun i => ⟨fun j => v ⟨i,j⟩,fun _ => h _,rfl⟩

lemma in_box (t s : ℝ) : c.In (box t s) x ↔ ∀ i, x i ∈ iDep p s :=
  ⟨fun h i => c.register_le (fun _ => le_rfl) (h i), fun h i => c.digit_zero le_rfl (h i)⟩

lemma in_spot {v} (h : v ∈ c.register d i) : c.In d (spot i v) := by
  intro k
  by_cases e : k = i
  · subst k; simpa [spot] using h
  · rw [spot,ite_eq_right e]; exact zero_mem _

variable {c}

namespace In

variable (hx : c.In d x)
include hx

lemma unpack : ∃ v, (∀ j, v j ∈ iDep p (d (some j))) ∧ x = c.bundle v := by
  have g (i) : ∃ y : Fin (a.width i) → WI p, (∀ j, y j ∈ iDep p (atPitch d i j)) ∧
      x i = ∑ j, c.base i ^ j.val * y j := hx i
  choose y hy eq using g
  exact ⟨fun j => y j.1 j.2,fun j => hy j.1 j.2,funext eq⟩

lemma soft (hd : Pos d) : a.Soft x := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ d Finset.univ_nonempty
  exact ⟨_,hd j,fun i => c.register_le (fun _ => hj _ (Finset.mem_univ _)) (hx i)⟩

lemma down (h : ∀ j, e (some j) ≤ d (some j)) : c.In e x :=
  fun i => c.register_anti (fun _ => h _) (hx i)

lemma add {y} (h : c.In d y) : c.In d (x+y) := fun i => add_mem (hx i) (h i)

lemma small (hd : Mono t i d) : x i ∈ safe p t :=
  c.register_le (fun _ => hd.lower _) (hx i)

lemma away (hd : Mono t i d) : ∀ k ≠ i, x k ∈ iDep p t :=
  fun k e => c.register_le (fun j => (hd.away k e j).ge) (hx k)

lemma fill (hd : Pos d) (ht : 0 < t) (hle : ∀ n, d n ≤ t) {z : S.Timbre p} {b}
    {v : a.String z} (h : Synch t (a.color z b x) v) :
    ∃ y, c.In d y ∧ a.color z b y = v := by
  obtain ⟨u,hu,e⟩ := (hx.soft hd).fill ht h
  exact ⟨_,hx.add (fun i => c.digit_zero (hle _) (hu i)),e⟩

end In

/-- Rewriting when increasing one digit depth. -/
lemma split (j : Fin (a.width i)) (h : ∀ m ≠ j, atPitch e i m ≤ atPitch d i m) {x}
    (hx : x ∈ c.register d i) :
    ∃ r ∈ iDep p (atPitch d i j), x - c.base i ^ j.val * r ∈ c.register e i := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨_,hy j,?_⟩
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  exact sum_mem fun m hm =>
    c.digit m (Tags.integralDepth_antitone (h m (Finset.mem_erase.mp hm).1) (hy m))

end Chroma
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
