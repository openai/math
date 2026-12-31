module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Note

/-!
# Tunes: lifting note frames to play through obstacles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {p n d : ℕ} [Fact p.Prime]
variable {k : Type} [CommRing k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {s : GhostSystem p G n} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

local notation "Te" => WittVector.teichmuller p
local notation "V" => Lat.Vec p n

namespace Ribbon

/-- Frames of all steps, with lifts. -/
@[ext (iff := false)]
structure Tune (w : Stave s d) (x : X A) where
  e : ∀ i, (w.tone i).Frame x
  u : Fin d → V A
  hit : ∀ i, w.Note x i (u i) (e i).vec

namespace Tune
variable {w : Stave s d} {x : X A} {y : X B} (t : Tune w x)

lemma exists_of_frame (e : ∀ i, (w.tone i).Frame x) : ∃ t : Tune w x, t.e = e := by
  choose u hu using fun i => note_surj (e i).vec
  exact ⟨⟨e,u,hu⟩,rfl⟩

def map (φ : A ⟶ B) (h : X.map φ x = y) : Tune w y where
  e i := (t.e i).map φ h
  u i := Lat.mapVec φ.hom.toRingHom (t.u i)
  hit i := by simpa using (t.hit i).map φ h

/-- Read residues successively, correcting by Teichmüller lifts. -/
def Plays (v : V A) (r : Fin d → A) : Prop :=
  ∃ f : Fin (d+1) → V A, f 0 = v ∧
    (∀ i : Fin d, w.Note x i (f i.castSucc) (r i • (t.e i).vec)) ∧
    ∀ i : Fin d, f i.succ = f i.castSucc - Te (r i) • t.u i

lemma exists_plays (v : V A) (hv : v ∈ w.slot x 0) : ∃ r, t.Plays v r := by
  let read (i : Fin d) (z : w.slot x i.castSucc) := (t.e i).coeff (w.blow x i z)
  have note (i) (z : w.slot x i.castSucc) :
      w.Note x i z.val (read i z • (t.e i).vec) := ⟨z.property, by simp [read]⟩
  let succ (i : Fin d) (z : w.slot x i.castSucc) : w.slot x i.succ :=
    ⟨z.val - Te (read i z) • t.u i, by
      rw [← note_zero]
      simpa using (note i z).sub ((t.hit i).scale (read i z))⟩
  let f : ∀ i, w.slot x i := Fin.induction ⟨v,hv⟩ succ
  refine ⟨fun i => read i (f i.castSucc), fun i => (f i).val, ?_, fun i => note _ _, ?_⟩
  · simp [f]
  · simp [f, succ]

variable {t} {v : Lat.Vec p n A} {r r' : Fin d → A}

lemma Plays.unique (h : t.Plays v r) (h' : t.Plays v r') : r = r' := by
  obtain ⟨f,h0,h1,h2⟩ := h
  obtain ⟨g,h0',h1',h2'⟩ := h'
  have eq (i : Fin d) (hi : f i.castSucc = g i.castSucc) : r i = r' i := by
    have := (hi ▸ h1 i : w.Note x i (g i.castSucc) _).unique (h1' i)
    simpa using congrArg (t.e i).coeff this
  have fg (j) : f j = g j := by
    induction j using Fin.induction with
    | zero => rw [h0,h0']
    | succ i ih => rw [h2,h2',eq i ih,ih]
  exact funext fun i => eq i (fg _)

lemma Plays.note (h : t.Plays v r) (i) (hr : ∀ j < i, r j = 0) :
    w.Note x i v ((t.e i).coeffL.symm (r i)) := by
  obtain ⟨f,h0,h1,h2⟩ := h
  have fv (j) (hj : j ≤ i.castSucc) : f j = v := by
    induction j using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      rw [h2, hr j hj, ih (show j ≤ i from le_of_lt hj)]
      simp
  have e : (t.e i).coeffL.symm (r i) = r i • (t.e i).vec := by
    apply (t.e i).coeffL.injective
    rw [LinearEquiv.apply_symm_apply]; simp
  rw [e, ← fv _ le_rfl]
  exact h1 i

lemma Plays.scale (c : A) (h : t.Plays v r) : t.Plays (Te c • v) (c • r) := by
  obtain ⟨f,h0,h1,h2⟩ := h
  refine ⟨fun i => Te c • f i, by simp only [h0], fun i => ?_, fun i => ?_⟩
  · simpa [mul_smul] using (h1 i).scale c
  · dsimp only; rw [h2]; simp [smul_sub, mul_smul]

lemma Plays.map (φ : A ⟶ B) (e : X.map φ x = y) (h : t.Plays v r) :
    (t.map φ e).Plays (Lat.mapVec φ.hom.toRingHom v) (φ.hom ∘ r) := by
  obtain ⟨f,h0,h1,h2⟩ := h
  refine ⟨fun i => Lat.mapVec φ.hom.toRingHom (f i), by simp only [h0], fun i => ?_, fun i => ?_⟩
  · simpa [Tune.map] using (h1 i).map φ e
  · dsimp only; rw [h2, map_sub, LinearMap.map_smulₛₗ]; simp [Tune.map]

lemma Plays.slot_last (h : t.Plays v 0) (hv : v ∈ w.slot x 0) :
    v ∈ w.slot x (Fin.last d) := by
  rw [← note_all hv]
  intro i
  simpa using h.note i (by simp)

lemma map_map {C : CommAlgCat.{0} k} [PerfectRing C p] {z : X C}
    (t : Tune w x) (φ : A ⟶ B) (h : X.map φ x = y) (ψ : B ⟶ C) (g : X.map ψ y = z) :
    (t.map φ h).map ψ g = t.map (φ ≫ ψ) (by rw [X.map_comp, h, g]) := by
  apply Tune.ext
  · funext i; exact Line.Frame.map_map ..
  · funext i j
    exact DFunLike.congr_fun
      (Ghost.map_comp ψ.hom.toRingHom φ.hom.toRingHom).symm (t.u i j)

end Tune
end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
