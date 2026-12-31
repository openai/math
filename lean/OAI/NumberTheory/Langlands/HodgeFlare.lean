module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Audio
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cabinet.CabinetBeam
public import OAI.NumberTheory.Langlands.Fall

/-! # Cross a sample batch with a cap test

One Tone per arithmetic marker; one resulting terminal cap per possible sample.
Transfer the terminal test through Jensen (via Ferry), selecting a sample.
Then apply this terminal bound to a pair at the broad width by persistence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace GradeSeq.Flow.Carries

variable {I : Type} {U : UFrame I} {S : GradeSeq.{0,0} U}
  {C : Batch.{0,0} U} {s w v : I → PosReal}
  {D : WidthDiv U s w} {F : S.Flow w v C}
variable [CutRepAPI] [U.CI]

lemma select_test (E : WidthDiv U w v) (K : WidthDiv U s v) (hd : D.Long)
    {f g} (h : F.Carries f g) (x : (S.win s).Flags) :
    ∃ c, S.test D x (f c) ≤ S.test K x g := by
  obtain ⟨c, hc⟩ := C.exists_le_mean (internal_test D h.1 x)
  refine ⟨c, hc.trans ?_⟩
  rw [← h.2]
  exact mean_test_le E K F.cutMap hd F.belowFirst h.1 x

end GradeSeq.Flow.Carries

namespace WeightMonodromy.Hodge.Crew

open EN ArithmeticGeometry.Langlands.Adic Sight _root_.Filter

variable [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ}
variable {C : Crew B t J} {s w v : ℕ → PosReal} {d : ℕ → Drift p} {Z : Type}

abbrev Choir (C : Crew B t J) (Z : Type) (d : ℕ → Drift p) :=
  (n : ℕ) → C.M n → Tone B Z (d n)

namespace Choir

variable (F : C.Choir Z d)

def y (x : ∀ n, (d n).T.X) : C.reel.Series (Matrix B.U B.Y (AinfC p)) :=
  fun n m => (F n m).q (x n)

def zz (x : ∀ n, (d n).T.X) : C.reel.Series (Matrix B.U Z (AinfC p)) :=
  fun n m => (F n m).r (x n)

variable [Fintype Z] {z : Z ↪ B.Ax J}

open Classical in
def keys (hz : Allowed z) (n : ℕ) : Finset (Probe (B.Tape (t.s n) J) (d n)) :=
  Finset.univ.image (fun m => C.probe n hz (F n m))

lemma mem_keys (hz : Allowed z) (n m) : C.probe n hz (F n m) ∈ F.keys hz n := by
  classical
  exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩

variable [ProbeAPI] [AudioAPI]

lemma beam (sm : SmoothingAPI.{0}) (hz : Allowed z) (n m x u) :
    (C.cab n).bank.Beam (C.probe n hz (F n m)) x u
      (C.micFlag z n ((F n m).q x) ((F n m).r x) u) := by
  have h := (C.cab n).beam sm (C.probe n hz (F n m)) x u
  unfold Cabinet.flag Cabinet.path at h
  simp_rw [AudioAPI.micRay] at h
  exact h

variable {G : ℕ → Type} {H : ℕ → ℝ}
variable [PatchTheorem] [UltraResults] [SortTheorem] [CutRepAPI]

def flag (z : Z ↪ B.Ax J) (L : LensSeq C.passive C.active G H)
    (S : C.Station w) (A : Route G H C.batch) (x : ∀ n, (d n).T.X) :
    (C.active.win w).Flags :=
  L.image A w (S.capPath z (F.y x) (F.zz x))

variable [∀ n, Mul (G n)] {L : LensSeq C.passive C.active G H}
  {A : Route G H C.batch}
  {ρ : ∀ n, Gp p → G n} {q : ∀ n, (d n).Trial}
  (S : C.Station w) (T : C.Station v)

lemma carries (hz : Allowed z)
    (P : Travel L A ρ q w v (fun n => (C.cab n).bank) (F.keys hz)) :
    P.flow.Carries
      (fun c => F.flag z L S (P.source c) (fun n => (P.x n (c n)).val))
      (F.flag z L T (tgt A ρ q) (fun n => (q n).c)) := by
  let g (n) m x := C.micFlag z n ((F n m).q x) ((F n m).r x)
  unfold flag
  refine P.beam (fun n a m => g n m (P.x n a).val (w n))
    (fun n m => g n m (q n).c (v n)) ?_ ?_ ?_
  · intro c e
    let x : ∀ n, (d n).T.X := fun n => (P.x n (c n)).val
    exact S.capPath_rep z (F.y x) (F.zz x) hz e
  · intro e
    let x : ∀ n, (d n).T.X := fun n => (q n).c
    exact T.capPath_rep z (F.y x) (F.zz x) hz e
  · exact Eventually.of_forall fun n m => ⟨_, F.mem_keys hz n m,
      fun _ => F.beam S.head.sm hz n m _ _, F.beam T.head.sm hz n m _ _⟩

lemma select_test (hz : Allowed z)
    {D : WidthDiv t.u s w} (hd : D.Long) (E : WidthDiv t.u w v) (K : WidthDiv t.u s v)
    (pass : Pass L A ρ q w v)
    (jensen : ∀ᶠ n in t.u.f, (L.lens n).Jensen (ρ n) (C.cab n).bank)
    (a : (C.active.win s).Flags) :
    ∃ x : ∀ n, (q n).U,
      C.active.test D a (F.flag z L S (fun n => src A ρ q n (x n)) (fun n => (x n).val)) ≤
      C.active.test K a (F.flag z L T (tgt A ρ q) (fun n => (q n).c)) := by
  obtain ⟨P⟩ := pass.travel _ (F.keys hz) jensen
  obtain ⟨c, hc⟩ := (F.carries S T hz P).select_test E K hd a
  exact ⟨fun n => P.x n (c n), hc⟩

end Choir

end WeightMonodromy.Hodge.Crew

end OAI.NumberTheory.Langlands
