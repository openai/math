module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.BiproConcrete

/-! Elementary Burst calculus -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst

open scoped Ac

variable {τ : Type*} {C D : Ac} {X Y Z : C} {n m : ℕ}

lemma Lifts.map {p : Burst τ X n} {b : Burst τ Y m} {inc : Mor Z X} {read : Mor Z Y}
    (h : p.Lifts b inc read) (f : AF C D) :
    (p.map f).Lifts (b.map f) (f.map inc) (f.map read) := by
  intro j
  obtain ⟨c, w, hw⟩ := h j
  refine ⟨fun i => f.map (c i), fun t => f.map (w t), fun t => ?_⟩
  rw [← f.map_seq, ← f.map_seq, (hw t).1, (hw t).2, f.map_sum]
  simp [Burst.map]

lemma lifts_iff {p : Burst τ X n} {b : Burst τ Y m} {inc : Mor Z X} {read : Mor Z Y} :
    p.Lifts b inc read ↔
    ∃ (c : Mor (copies (Fin m) Y) (copies (Fin n) X)) (w : τ → Mor (copies (Fin m) Y) Z),
      ∀ t, w t ≫ₐ read = b.eval t ∧ w t ≫ₐ inc = c ≫ₐ p.eval t := by
  constructor
  · intro h
    choose c w hw using h
    refine ⟨bipro.desc (fun j => bipro.lift (c j)), fun t => bipro.desc (fun j => w j t),
      fun t => ⟨bipro.ext_out fun j => ?_, bipro.ext_out fun j => ?_⟩⟩
    · simp [eval, (hw j t).1]
    · simp [eval, bipro.lift_desc, (hw j t).2]
  · rintro ⟨c, w, hw⟩ j
    refine ⟨fun i => (bipro.incl (fun _ => Y) j ≫ₐ c) ≫ₐ bipro.proj (fun _ => X) i,
      fun t => bipro.incl (fun _ => Y) j ≫ₐ w t, fun t => ⟨?_, ?_⟩⟩
    · simp [(hw t).1, eval]
    · rw [← bipro.lift_desc]
      simp only [bipro.lift_eta]
      simp [(hw t).2, eval]

lemma eval_natural {p : Burst τ X n} {b : Burst τ Y n} {f : Mor X Y}
    (hf : ∀ i t, p.pulse i t ≫ₐ f = f ≫ₐ b.pulse i t) (t : τ) :
    p.eval t ≫ₐ f = bipro.map (fun _ => f) ≫ₐ b.eval t := by
  refine bipro.ext_out fun i => ?_
  simp [eval, hf]

variable [Abel C] [Abel D]

lemma reliable_iff {b : Burst τ X n} :
    b.Reliable ↔ ∃ d : Finset τ, (bipro.lift (fun t : d => b.eval t)).Monic := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, fun _ _ h => hd _ _ fun t ht => by
      simpa using congrArg (fun x => bipro.proj (fun _ => X) (⟨t, ht⟩ : d) x) h⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, fun _ _ h => hd (bipro.el_ext fun t => by simp [h _ t.prop])⟩

lemma Reliable.map {b : Burst τ X n} {f : AF C D}
    (h : b.Reliable) (hf : f.Exact) : (b.map f).Reliable := by
  obtain ⟨d, hd⟩ := reliable_iff.mp h
  refine reliable_iff.mpr ⟨d, ?_⟩
  have mono := (f.biproIso (fun _ : Fin n => X)).inv_monic.seq
    ((hf.map_monic hd).seq (f.biproIso (fun _ : d => X)).hom_monic)
  simp_rw [AF.biproIso_lift, bipro.seq_lift, eval, AF.biproIso_desc] at mono
  exact mono

lemma reliable_of_family {I : Type*} [Finite I] {A : I → C}
    {p : Burst τ X n} {b : ∀ i, Burst τ (A i) n} (hb : ∀ i, (b i).Reliable)
    (f : ∀ i, Mor X (A i)) (hinj : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (hf : ∀ i j t, p.pulse j t ≫ₐ f i = f i ≫ₐ (b i).pulse j t) :
    p.Reliable := by
  classical
  let := Fintype.ofFinite I
  choose d hd using hb
  refine ⟨Finset.univ.biUnion d, fun x y h => bipro.el_ext fun j =>
    hinj _ _ fun i => ?_⟩
  let g := bipro.map (fun _ : Fin n => f i)
  have hxy : g x = g y := by
    refine hd i _ _ fun t ht => ?_
    simp only [← Mor.seq_apply, g, ← eval_natural (hf i)]
    simp [h t (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩)]
  simpa [g] using congrArg (fun z => bipro.proj (fun _ => A i) j z) hxy

lemma Reliable.pull {b : Burst τ X n} (h : b.Reliable) (e : IsoA Y X) :
    (b.pull e).Reliable :=
  reliable_of_family (A := fun _ : Unit => X) (fun _ => h) (fun _ => e.hom)
    (fun _ _ H => e.hom_monic (H ())) (by simp [Burst.pull])

lemma reliable_sum {I : Type*} [Finite I] {A : I → C} {b : ∀ i, Burst τ (A i) n}
    (h : ∀ i, (b i).Reliable) : (sum b).Reliable :=
  reliable_of_family h (bipro.proj A) (fun _ _ => bipro.el_ext) (by simp [sum])

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
