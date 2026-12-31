module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Scan

/-!
# Locality of readout ports; peak
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Tray

section
variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]
  {b : Rig U R ι}

namespace Rig

namespace Pick

variable {p q r : b.Pick}

lemma Sub.trans (h : p.Sub q) (k : q.Sub r) : p.Sub r := by
  intro i a
  obtain ⟨u,hu⟩ := h i a
  obtain ⟨v,hv⟩ := k i a
  exact ⟨u.trans v, by rw [Port.trans_assoc, hu, hv]⟩

lemma Sub.apart (h : p.Sub q) (k : q.Apart r) : p.Apart r := by
  intro i a
  obtain ⟨u,e⟩ := h i a
  rw [e]; exact (k i a).pre_left _

lemma Apart.sum_right (h : p.Apart q) : q.Sub h.sum :=
  fun i a => ⟨_,(h i a).right_pair.symm⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Apart.sum_apart (h : p.Apart q) (k : p.Apart r) (l : q.Apart r) :
    h.sum.Apart r := by
  intro i a x y z
  simp only [sum, Port.Apart.put_pair]
  rw [l i a, k i a]

end Pick

variable (b)

lemma apart_back (s) : b.back.Apart (b.axes s) := b.apart_back_front _

/-- Joint pick, hidden plus a block. -/
abbrev peak (s : Set ι) := (b.apart_back s).sum

lemma same_axes (s : Set ι) (i a x y) :
    (b.axes s).Same i a x y ↔ ∀ k ∈ s, x.2 k = y.2 k := by
  change ((b i).g.axes s).get x.2 = ((b i).g.axes s).get y.2 ↔ _
  simp only [DigitPack.axes, funext_iff, Port.get_slots, Subtype.forall]

lemma same_peak (s : Set ι) (i a x y) :
    (b.peak s).Same i a x y ↔ x.1 = y.1 ∧ ∀ k ∈ s, x.2 k = y.2 k := by
  rw [peak, Pick.Apart.same, b.same_axes]; rfl

lemma apart_peak {s t} (d : Disjoint s t) : (b.peak s).Apart (b.axes t) :=
  Pick.Apart.sum_apart _ (b.apart_back _) (fun _ _ => (Port.apart_slots _ d).post _)

lemma peak_outside {s} (i a x y) {k} (hk : k ∉ s) :
    (((b.peak s).port i a).put x y).2 k = x.2 k :=
  Port.put_slots_out (fun _ => (b i).g.Solo) hk _ _

lemma sub_peak {s} (p : b.Pick)
    (outside : ∀ i a x y k, k ∉ s → ((p.port i a).put x y).2 k = x.2 k)
    (inner : ∀ i a x y z, (b.peak s).Same i a x y →
      (b.peak s).Same i a ((p.port i a).put x z) ((p.port i a).put y z)) :
    p.Sub (b.peak s) := by
  intro i a
  simp only [eq_comm (a := p.port i a)]
  apply Port.factor_put
  intro x y u z
  have hin := inner i a
    (((b.peak s).port i a).put x u) (((b.peak s).port i a).put y u) z (by
      simp only [Pick.Same, Port.get_put])
  unfold Pick.Same at hin
  have hin' := (b.same_peak ..).mp
    (hin.trans (Port.get_put _ x _).symm)
  refine Prod.ext hin'.1 (funext (fun k => ?_))
  by_cases hk : k ∈ s
  · exact hin'.2 k hk
  rw [outside _ _ _ _ _ hk, b.peak_outside _ _ _ _ hk, b.peak_outside _ _ _ _ hk]

end Rig

end

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {j : ι} {b : Rig U R ι}

namespace Rig.Line

variable (v : b.Line j) (u : b.Sensor)

lemma sub_peak {s} (hj : j ∈ s) (hz : ∀ i, v.coef i ∈ zone s) :
    (v.pick u).Sub (b.peak s) := by
  refine b.sub_peak _ (fun _ _ _ _ _ hk =>
    v.put_other _ _ _ _ _ (ne_of_mem_of_not_mem hj hk).symm) ?_
  intro i a x y z h
  rw [b.same_peak] at h ⊢
  refine ⟨h.1, fun k hk => ?_⟩
  erw [v.put_snd, v.put_snd, Pi.add_apply, Pi.add_apply,
      dot_eq (hz i) h.2, h.2 k hk, h.1]

lemma apart_axes {s} (hj : j ∉ s) (hz : ∀ i, v.coef i ∈ zone sᶜ) :
    (v.pick u).Apart (b.axes s) :=
  (v.sub_peak u hj hz).apart (b.apart_peak disjoint_compl_left)

lemma back_off : b.back.Off (v.pick u) := fun _ _ _ _ => rfl

lemma axes_off {s} (hj : j ∉ s) : (b.axes s).Off (v.pick u) :=
  fun _ _ _ _ => (b.same_axes ..).mpr fun _ hk => v.put_other _ _ _ _ _
    (ne_of_mem_of_not_mem hk hj)

set_option backward.isDefEq.respectTransparency.types false in
lemma off {k} (w : b.Line k) (o) (hz : ∀ i, v.coef i k = 0) :
    (v.pick u).Off (w.pick o) := by
  intro i a x y
  apply (v.same ..).mpr
  rw [w.put_fst, w.put_snd, dotProduct_add, dotProduct_single, hz, zero_mul, add_zero]

end Rig.Line

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
