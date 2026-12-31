module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Cue.Window

/-!
# Coherence parameters for monomial roots of the trait

Independent of measurement recipes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}

open Polynomial

structure Root (s s' : Sunset l) (n : ℕ+) : Prop where
  t : s.t = s'.t ^ n.val
  floor : s'.floor ≤ s.floor

namespace Root

variable {s s' s'' : Sunset l} {n m : ℕ+}

lemma refl (s : Sunset l) : Root s s 1 := ⟨by simp, le_rfl⟩

lemma trans (a : Root s s' n) (b : Root s' s'' m) :
    Root s s'' (m*n) :=
  ⟨by rw [a.t,b.t, ← pow_mul]; rfl, b.floor.trans a.floor⟩

end Root

lemma rootEval {G : Ground} (K : FieldOver G) (t : unitBall K.K) (x : G.k[X]) (n : ℕ) :
    K.evalAt t (x.comp (X^n)) = K.evalAt (t^n) x := by
  simp [FieldOver.evalAt, aeval_comp]

def zoom (n : ℕ+) : WithTop ℕ+ → WithTop ℕ+ := WithTop.map (n * ·)

@[simp] lemma zoom_top (n : ℕ+) : zoom n ⊤ = ⊤ := rfl

@[simp] lemma zoom_coe (n m : ℕ+) : zoom n m = ↑(n * m) := rfl

lemma zoom_mono (n) : Monotone (zoom n) := by
  intro m k h
  cases k with
  | top => exact le_top
  | coe k =>
    cases m with
    | top => simp at h
    | coe m =>
      rw [zoom_coe,zoom_coe]
      exact WithTop.coe_le_coe.mpr (Nat.mul_le_mul_left n
        (WithTop.coe_le_coe.mp h : m ≤ k))

lemma power_zoom {R : Type} [Semiring R] (t : R) (n m) :
    Precision.power t (zoom n m) = Precision.power (t^n.val) m := by
  cases m with
  | top => rfl
  | coe m => exact pow_mul _ n.val m.val

variable {s s' : Sunset l} {n : ℕ+}

def Pin.root (n : ℕ+) (P : Pin l) : Pin l where
  q := P.q.comp (X ^ n.val)
  vanish := by
    rw [eval_comp,eval_pow,eval_X,zero_pow n.pos.ne',P.vanish]
  N := zoom n P.N

lemma Pin.fits_root (a : Root s s' n) (P : Pin l) (z) :
    (P.root n).Fits s' z ↔ P.Fits s z := by
  rw [Pin.fits_iff,Pin.fits_iff]
  change (∃ x, _ ∧ Precision.power s'.t (zoom n P.N) ∣
    x - l.field.evalAt s'.t (P.q.comp (X^n.val))) ↔ _
  rw [power_zoom, rootEval, ← a.t]

lemma Root.taggable (a : Root s s' n) {z} (h : s.Taggable z) : s'.Taggable z :=
  ⟨_, Pin.tagged_of_exact ((Pin.fits_root a _ _).mpr (Pin.fits_facsimile.mpr h)) rfl⟩

namespace Cue

def focus (u : Cue l) (s' : Sunset l) (n : ℕ+) : Cue l :=
  ⟨s', fun i => (u.pin i).root n⟩

lemma fits_focus (u : Cue l) (a : Root u.sunset s' n) (q) :
    (u.focus s' n).Fits q ↔ u.Fits q := by
  rw [fits_iff, fits_iff]
  exact forall_congr' (fun i => Pin.fits_root a _ _)

lemma Illuminates.root {q : l.Quake} {b : q.shape.Pivot}
    (h : Illuminates s q b) (a : Root s s' n) :
    Illuminates s' q b :=
  ⟨a.taggable h.x, a.taggable h.y, h.div⟩

structure Zoom (u v : Cue l) (n : ℕ+) : Prop where
  root : Root u.sunset v.sunset n
  le (i) : zoom n (u.pin i).N ≤ (v.pin i).N

lemma focus_zoom (u : Cue l) (a : Root u.sunset s' n) :
    u.Zoom (u.focus s' n) n := ⟨a, fun _ => le_rfl⟩

variable {u v w : Cue l} {q : l.Quake} {m : ℕ+}

lemma Below.one (a : u.Below v) : u.Zoom v 1 := by
  refine ⟨a.sunset ▸ .refl _, fun i => ?_⟩
  refine le_trans ?_ (a.le i)
  cases (u.pin i).N <;> simp

lemma Zoom.trans (a : u.Zoom v n) (b : v.Zoom w m) : u.Zoom w (m*n) := by
  refine ⟨a.root.trans b.root, fun i => ?_⟩
  refine le_trans ?_ ((zoom_mono m (a.le i)).trans (b.le i))
  cases (u.pin i).N <;> simp [mul_assoc]

lemma Zoom.extend (a : u.Zoom v n) (b : v.Below w) : u.Zoom w n := by
  simpa using a.trans b.one

lemma window_zoom (a : Root s s' n) (h : u ∈ Window s q) :
    ∃ v ∈ Window s' q, u.Zoom v n := by
  obtain ⟨rfl,e⟩ := h
  exact ⟨_, ⟨rfl, (fits_focus u a q).mpr e⟩, focus_zoom u a⟩

/-- Common refinement in cue precision (also clearance floor).
Give earlier fitted cues for the same quake, with roots specified.
E.g. cues for either bank (same tags as the quake).
Assume nonempty target window only for empty family. -/
lemma window_joint (ne : (Window s q).Nonempty)
    {I : Type} (u : I → Cue l) (n : I → ℕ+) (A : Finset I)
    (h : ∀ i ∈ A, (u i).Fits q ∧ Root (u i).sunset s (n i)) :
    ∃ v ∈ Window s q, ∀ i ∈ A, (u i).Zoom v (n i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨v,b⟩ := ne
    exact ⟨v,b,by simp⟩
  | insert i A hi ih =>
    simp only [Finset.forall_mem_insert] at h
    obtain ⟨v,b,c⟩ := ih h.2
    obtain ⟨w,e,f⟩ := window_zoom (u := u i) h.1.2 ⟨rfl,h.1.1⟩
    obtain ⟨p,a,d,g⟩ := window_directed s q v b w e
    refine ⟨p,a,?_⟩
    simp only [Finset.forall_mem_insert]
    exact ⟨f.extend g, fun j hj => (c j hj).extend d⟩

end Cue
end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
