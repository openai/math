module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MerActor

/-!
# Entry coordinates and assembly for actors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E I A B : Type} [CommRing A] [CommRing B]

lemma MatFamily.joint_injective (f : I → A →+* B)
    (hf : ∀ {x y}, (∀ i, f i x = f i y) → x = y)
    {x y : MatFamily n E A} (h : ∀ i, MatFamily.map (f i) x = MatFamily.map (f i) y) :
    x = y := by
  ext e j k
  exact hf (fun i => congrArg (fun m => m e j k) (h i))

lemma MatFamily.assemble (f : I → A →+* B)
    (x : I → MatFamily n E B) (h : ∀ e j k, ∃ a, ∀ i, f i a = x i e j k) :
    ∃ y : MatFamily n E A, ∀ i, MatFamily.map (f i) y = x i := by
  choose u hu using h
  exact ⟨fun e => Matrix.of (u e), fun _ => by ext; apply hu⟩

namespace Gauge

lemma assemble (f : I → A →+* B)
    (hf : ∀ {x y}, (∀ i, f i x = f i y) → x = y)
    (x : I → Gauge n E B)
    (h : ∀ e j k, ∃ a, ∀ i, f i a = matrix (x i) e j k)
    (h' : ∀ e j k, ∃ a, ∀ i, f i a = matrix (x i)⁻¹ e j k) :
    ∃ y : Gauge n E A, ∀ i, map (f i) y = x i := by
  obtain ⟨u,hu⟩ := MatFamily.assemble f (fun i => matrix (x i)) h
  obtain ⟨v,hv⟩ := MatFamily.assemble f _ h'
  have huv : u * v = 1 := MatFamily.joint_injective f hf fun _ => by simp [hu,hv]
  have hvu : v * u = 1 := MatFamily.joint_injective f hf fun _ => by simp [hu,hv]
  exact ⟨ofMatrix u v huv hvu,fun i => matrix_injective (hu i)⟩

end Gauge

lemma Step.across_joint {s : Step n E} {t : A} {x y : MatFamily n E A}
    (f : I → A →+* B) (hf : ∀ {a b}, (∀ i, f i a = f i b) → a = b)
    (h : ∀ i, s.Across (f i t) (MatFamily.map (f i) x) (MatFamily.map (f i) y)) :
    s.Across t x y := by
  simp only [Step.Across, SemiconjBy, ← Step.map_shrink, ← map_mul] at h
  exact ⟨MatFamily.joint_injective f hf (fun i => (h i).1),
    MatFamily.joint_injective f hf (fun i => (h i).2)⟩

namespace Wall.Shape

variable {R : Roster} (S : Shape R)

inductive Lens
  | src (i : R.I) (j : (S.profile i).Panel) (e : (S.profile i).Factors j)
      (k l : Fin ((S.profile i).size j))
  | dst (i : R.I) (j : (S.profile i).Panel) (e : (S.profile i).Factors j)
      (k l : Fin ((S.profile i).size j))
  | close (i : R.I) (e : R.E) (k l : Fin R.n)

namespace Changes

variable {S}

def lens (x : S.Changes A) : S.Lens → A
  | .src i j e k l => Gauge.matrix ((x i).1 j).1 e k l
  | .dst i j e k l => Gauge.matrix ((x i).1 j).2 e k l
  | .close i e k l => Gauge.matrix (x i).2 e k l

lemma lens_map (f : A →+* B) (x : S.Changes A) (k) :
    (map f x).lens k = f (x.lens k) := by cases k <;> rfl

lemma ext_lens {x y : S.Changes A} (h : ∀ k, x.lens k = y.lens k) : x = y := by
  funext i
  refine Prod.ext (funext fun j => Prod.ext (Gauge.matrix_injective ?_) (Gauge.matrix_injective ?_))
    (Gauge.matrix_injective ?_)
  · ext; exact h (.src ..)
  · ext; exact h (.dst ..)
  · ext; exact h (.close ..)

lemma assemble (f : I → A →+* B) (hf : ∀ {a b}, (∀ i, f i a = f i b) → a = b)
    (x : I → S.Changes B)
    (h : ∀ k, ∃ a, ∀ i, f i a = (x i).lens k)
    (h' : ∀ k, ∃ a, ∀ i, f i a = lens (x i)⁻¹ k) :
    ∃ y : S.Changes A, ∀ i, map (f i) y = x i := by
  choose s hs using fun j k => Gauge.assemble f hf (fun i => ((x i j).1 k).1)
    (fun _ _ _ => h (.src ..)) (fun _ _ _ => h' (.src ..))
  choose d hd using fun j k => Gauge.assemble f hf (fun i => ((x i j).1 k).2)
    (fun _ _ _ => h (.dst ..)) (fun _ _ _ => h' (.dst ..))
  choose c hc using fun j => Gauge.assemble f hf (fun i => (x i j).2)
    (fun _ _ _ => h (.close ..)) (fun _ _ _ => h' (.close ..))
  exact ⟨fun j => (fun k => (s j k,d j k), c j),fun _ => funext fun _ => Prod.ext
    (funext fun k => Prod.ext (hs ..) (hd ..)) (hc ..)⟩

lemma fit_joint (f : I → A →+* B) (hf : ∀ {a b}, (∀ i, f i a = f i b) → a = b)
    {x : S.Changes A} {t} (h : ∀ i, Fit (fun j => f i (t j)) (map (f i) x)) :
    Fit t x :=
  fun j k => Step.across_joint f hf (fun i => h i j k)

variable {L : Type} [NormedCommRing L] {x y : S.Changes L} {δ : ℝ}

lemma Pole.inv (h : x.Pole δ) : Pole x⁻¹ δ :=
  ⟨fun _ _ => (h.src _ _).inv,fun _ _ => (h.dst _ _).inv,fun _ => (h.close _).inv⟩

lemma Pole.lens (h : x.Pole δ) (k) : ‖x.lens k‖ ≤ Real.exp δ := by
  cases k
  · exact (h.src _ _).1 ..
  · exact (h.dst _ _).1 ..
  · exact (h.close _).1 ..

lemma Agrees.lens (h : x.Agrees y δ) (k) : ‖x.lens k - y.lens k‖ ≤ Real.exp (-δ) := by
  cases k
  · exact (h.src _ _).1 ..
  · exact (h.dst _ _).1 ..
  · exact (h.close _).1 ..

end Changes
end Wall.Shape
end OAI.NumberTheory.Langlands.LatticeModifications
