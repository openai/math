module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bulletin

/-!
# Trial existence and larger-window execution

Windows can always be covered. Durations in the lab can be prescribed
sufficiently pointwise-large. In the last result this quantifier also
permits intersecting over any finite list of words after choosing the
samples and widths.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {I : Type} (Λ : Lab S p) {w : Word l}

theorem cover {q : Filter I} (r : Run I w) (hr : r.Valid q) (h : I → ℝ) :
    ∃ W ≥ h, ∀ᶠ T in atTop, Λ.Allowed r.station w.a q ⟨W,T⟩ := by
  obtain ⟨b,hb⟩ := w.nonempty
  refine ⟨fun i => max 1 (max (h i) (r.m i b).M),
    fun _ => le_max_of_le_right (le_max_left ..), ?_⟩
  exact allowed _ _ _ (fun _ => zero_lt_one.trans_le (le_max_left ..))
    (tendsto_atTop_mono (fun _ => le_max_of_le_right (le_max_right ..))
      (hr.large hb))

theorem trials (w : Word l) (b : Bank) : ∃ t : Λ.Trial w, t.b = b := by
  obtain ⟨r,hr⟩ := w.running
  obtain ⟨u,hu⟩ := exists_ultrafilter_iff.mpr (inferInstance : (atTop : Filter ℕ).NeBot)
  obtain ⟨W,_,hW⟩ := cover Λ r (hr.mono hu) 0
  obtain ⟨T,hT⟩ := hW.exists
  exact ⟨⟨_,r,⟨u⟩,hr.mono hu,_,hT,b⟩,rfl⟩

theorem Bulletin.larger_windows (H : Λ.Bulletin w)
    (hw : w.Unary) {q : Filter I} [q.NeBot] (r : Run I w) (hr : r.Valid q)
    (b : Bank) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ a, ∀ h, ∃ W ≥ h, ∀ᶠ T in atTop,
      Λ.Allowed r.station w.a q ⟨W,T⟩ ∧
      (Λ.assay r.station w.a b ⟨W,T⟩).Hits q a c (w.volume - ε) := by
  obtain ⟨a,ha⟩ := H.growing q r hw hr b c hc ε he
  refine ⟨a, fun h => ?_⟩
  obtain ⟨W,ge,hW⟩ := cover Λ r hr h
  exact ⟨W,ge,hW.mono fun _ ok => ⟨ok,ha _ ok⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab
