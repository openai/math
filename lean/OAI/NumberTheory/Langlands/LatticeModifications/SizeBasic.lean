module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Size

/-!
# Basic size and agreement lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Gauge

lemma exists_pole {n : ℕ} {E R : Type} [Finite E] [NormedCommRing R] (x : Gauge n E R) :
    ∃ b : ℝ, x.Pole b := by
  have h (y : Gauge n E R) : ∃ b, (matrix y).Pole b := by
    obtain ⟨b,hb⟩ := (Set.finite_range (fun p : E × Fin n × Fin n =>
      ‖matrix y p.1 p.2.1 p.2.2‖)).bddAbove
    exact ⟨b, fun e i j => (hb ⟨(e,i,j),rfl⟩).trans (Real.add_one_le_exp b |>.trans' (by linarith))⟩
  obtain ⟨b,hb⟩ := h x
  obtain ⟨c,hc⟩ := h x⁻¹
  exact ⟨_, hb.mono (le_max_left b c), hc.mono (le_max_right ..)⟩

end Gauge

namespace Wall

open Shape Filter

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

namespace Scene.MerTune

lemma exists_size (u : C.MerTune Q) : ∃ r, u.Size r := by
  have bound {n E B} [Finite E] [NormedCommRing B] (x : Gauge n E B) :
      ∀ᶠ r in atTop, x.Pole r :=
    eventually_atTop.mpr (x.exists_pole.imp fun _ h _ => h.mono)
  have h₁ : ∀ᶠ r in atTop, ∀ i j, ((u i).data.before j).Pole r := by
    simp only [eventually_all]
    exact fun _ _ => bound _
  have h₂ : ∀ᶠ r in atTop, ∀ i, (u i).data.last.Pole r := eventually_all.mpr fun _ => bound _
  have h₃ : ∀ᶠ r in atTop, ∀ i, (u.close i).Pole r := eventually_all.mpr fun _ => bound _
  have h₄ : ∀ᶠ r in atTop, ∀ i, (u.tail i).Pole r := eventually_all.mpr fun _ => bound _
  obtain ⟨r,h,h₁,h₂,h₃,h₄⟩ := ((eventually_ge_atTop 0).and (h₁.and (h₂.and (h₃.and h₄)))).exists
  exact ⟨r,h,⟨h₁,h₂⟩,h₃,h₄⟩

variable {C' C'' : Scene S F} {u : C.MerTune Q} {v : C'.MerTune Q} {w : C''.MerTune Q} {δ ε : ℝ}

lemma Size.mono (h : u.Size δ) (le : δ ≤ ε) : u.Size ε :=
  ⟨h.nonneg.trans le,
    ⟨fun i j => (h.data.before i j).mono le, fun i => (h.data.last i).mono le⟩,
    fun i => (h.close i).mono le, fun i => (h.tail i).mono le⟩

namespace Agrees

lemma data (h : u.Agrees v δ) : u.data.Agrees v.data δ :=
  ⟨h.before,h.last⟩

lemma refl (u : C.MerTune Q) (δ) : u.Agrees u δ :=
  ⟨fun _ => by simp [(Real.exp_pos _).le],
    fun _ _ => .refl .., fun _ => .refl .., fun _ => .refl .., fun _ => .refl ..⟩

lemma symm (h : u.Agrees v δ) : v.Agrees u δ :=
  ⟨fun i => by rw [norm_sub_rev]; exact h.tag i,
    fun i j => (h.before i j).symm, fun i => (h.last i).symm,
    fun i => (h.close i).symm, fun i => (h.tail i).symm⟩

lemma trans (h : u.Agrees v δ) (k : v.Agrees w δ) : u.Agrees w δ :=
  ⟨fun i => by
      rw [← sub_add_sub_cancel _ (C'.tag i).mer]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h.tag i) (k.tag i)),
    fun i j => (h.before i j).trans (k.before i j), fun i => (h.last i).trans (k.last i),
    fun i => (h.close i).trans (k.close i), fun i => (h.tail i).trans (k.tail i)⟩

lemma mono (h : u.Agrees v δ) (le : ε ≤ δ) : u.Agrees v ε :=
  ⟨fun i => (h.tag i).trans (Real.exp_le_exp.mpr (neg_le_neg le)),
    fun i j => (h.before i j).mono le, fun i => (h.last i).mono le,
    fun i => (h.close i).mono le, fun i => (h.tail i).mono le⟩

end Agrees
end Scene.MerTune
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
