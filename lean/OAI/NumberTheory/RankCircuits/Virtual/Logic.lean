module

public import OAI.NumberTheory.RankCircuits.Virtual.Profiles
public import OAI.NumberTheory.RankCircuits.Config.Basic

/-!
# The canonical (worst) profile by pure logic
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

variable {K α β : Type} [Field K]

omit [NormedField L] in
lemma all_imp {w : Word S L α} {P Q}
    (h : w.All P) (g : ∀ f, P f → Q f) : w.All Q := by
  induction w with
  | leaf f => exact g f h
  | cut _ _ _ _ ih => exact ih h
  | add _ _ ih jh | mul _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

/-- A possible profile at this state. -/
structure Theory (v : K →+* L) (c : Config S K α) (ts : Multiset (ATest S L α))
    (N : ℝ → Word S L α → ℝ) : Prop where
  model (x) : Realizable.{1} (N x)
  transport {x y w} (hx : Word.All (c.Holds (S.core x)) w)
      (hy : Word.All (c.Holds (S.core y)) w)
      (F : Frame S) {U} (h : IsCell U) (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    N y (w.cut F U h) ≤ exp d * N x (w.cut F U h)
  wall (x) (F : Frame S) (z : F.M) (f : α → L)
      (hx : c.Holds (S.core x) f) (hz : c.Holds (Scene.shift x (F.site z)) f)
      (hf : ∀ a, ‖f a‖ ≤ 1) {U} (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪z,k⟫) :
    N x ((Word.leaf f).cut F U h) ≤ exp (-b)
  test {t} (ht : t ∈ ts) :
    Meets (N t.center) t.word t.F t.U (fun r => t.h+t.d*r)
  sensor {z} (hz : z ∈ c.sensors)
      {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
      (F : Frame S) (i : Band) (t : ℝ) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ z.tent x r) :
    N x ((Word.leaf (fun j => v (z.read j))).cut F (F.slab i) (F.slab_cell i)) ≤ exp (-t)

variable (v : K →+* L) (c : Config S K α) (ts : Multiset (ATest S L α))

lemma exists_worst [Finite α] : ∃ N, Theory v c ts N ∧ ∀ n, Theory v c ts n → n ≤ N := by
  choose N model low high using fun x => realize_sup (fun i : {n // Theory v c ts n} => i.2.model x)
  refine ⟨N,⟨model,?_,?_,?_,?_⟩, fun n h x => low x ⟨n,h⟩⟩
  · intro x y w hx hy F U h d hd
    exact high _ _ _ (mul_nonneg (Real.exp_pos _).le (real_nn (model x) _)) fun i =>
      (i.2.transport hx hy F h d hd).trans
        (mul_le_mul_of_nonneg_left (low x i _) (Real.exp_pos _).le)
  · intros
    apply high _ _ _ (Real.exp_pos _).le
    intro i; apply i.2.wall <;> assumption
  · exact fun ht V h g b hb => high _ _ _ (Real.exp_pos _).le fun i => i.2.test ht V h g b hb
  · exact fun hz _ hx hr F i t h => high _ _ _ (Real.exp_pos _).le fun j => j.2.sensor hz hx hr F i t h

def worst [Finite α] := (exists_worst v c ts).choose

lemma worst_theory [Finite α] : Theory v c ts (worst v c ts) :=
  (exists_worst v c ts).choose_spec.1

variable {v c ts}

lemma Theory.le [Finite α] {N} (h : Theory v c ts N) : N ≤ worst v c ts :=
  (exists_worst v c ts).choose_spec.2 N h

lemma Theory.restrict (m : ℝ) (f : β → α) {d us N}
    (h : Theory v (Config.pull f (Config.shift m c) + d)
      ((ts.map (ATest.shift m)).map (ATest.pull f) + us) N) :
    Theory v c ts (fun x w => N (x+m) (w.map f)) := by
  have lift {B : Type} {g : α → B} {x} (hg : c.Holds (S.core x) g) :
      (Config.pull f (Config.shift m c) + d).Holds (S.core (x+m)) (g ∘ f) := by
    rw [← Scene.shift_core]
    exact ((hg.shift m).pull f).add
  constructor
  · exact fun x => (h.model _).map f
  · intro x y w hx hy F U g b hb
    rw [Word.map]
    apply h.transport _ _ F g b
    · simpa using hb
    · rw [Word.all_map]; exact all_imp hx fun _ => lift
    · rw [Word.all_map]; exact all_imp hy fun _ => lift
  · intro x F z a hx hz ha U g b hb
    rw [Word.map,Word.map]
    apply h.wall _ F z _ (lift hx) _ (fun _ => ha _) g b hb
    rw [← Scene.shift_shift]
    exact ((hz.shift m).pull f).add

  · intro t ht V hv g b hb
    refine h.test (t := (t.shift m).pull f) ?_ V hv g b hb
    rw [Multiset.mem_add,Multiset.map_map]
    exact .inl (Multiset.mem_map.mpr ⟨t,ht,rfl⟩)
  · intro z hz x hx hr F i t ht
    rw [Word.map,Word.map]
    let z' : Sensor K β := ⟨z.band, z.read ∘ f, z.center+m, z.size⟩
    have hm : z'.minus = z.minus+m := by simp [Sensor.minus,z']; ring
    have hp : z'.plus = z.plus+m := by simp [Sensor.plus,z']; ring
    refine h.sensor (z := z') ?_ ?_ (lift hr) F i t ?_
    · unfold Config.pull Config.shift
      rw [Config.sensors_add,Config.sensors_map,Config.sensors_map,Multiset.map_map]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨z,hz,rfl⟩))
    · simpa [hm,hp] using hx
    · intro r hr
      rw [Sensor.tent,hm,hp,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
      exact ht r hr

end OAI.NumberTheory.RankCircuits.Virtual
