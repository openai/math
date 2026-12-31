module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Actor

/-!
# Actors of a framed tuple
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

variable {R : Roster} {S : Shape R}
  {A L B M : Type} [CommRing A] [CommRing L] [Algebra A L]
  [CommRing B] [CommRing M] [Algebra B M]
  {D : (i : R.I) → Tags (S.profile i) A L} {D' : (i : R.I) → Tags (S.profile i) B M}

structure Transfer (x y : (i : R.I) → (D i).Framed) (a : S.Changes A) : Prop where
  fit : Changes.Fit (fun j => (D j.1).tag j.2) a
  act (i : R.I) : Tags.Framed.act (D := D i) (fit.actor i : _) (x i) = y i

namespace Transfer

variable {x y : (i : R.I) → (D i).Framed} {a : S.Changes A}

lemma one (x : (i : R.I) → (D i).Framed) : Transfer x x 1 :=
  ⟨Changes.fit_one _,fun i => (x i).act_one⟩

lemma string (h : Transfer x y a) (i) : (x i).string = (y i).string := by
  rw [← h.act,Tags.Framed.string_act]

lemma close (h : Transfer x y a) (i) :
    Gauge.map (algebraMap A L) (a i).2 = (y i).close⁻¹ * (x i).close := by
  rw [← h.act,eq_inv_mul_iff_mul_eq]
  exact Tags.Framed.close_act ..

lemma src (h : Transfer x y a) (i j) :
    Gauge.map (algebraMap A L) ((a i).1 j).1 = ((y i).tail j)⁻¹ * (x i).tail j := by
  rw [← h.act,eq_inv_mul_iff_mul_eq]
  exact Tags.Framed.tail_act ..

lemma dst (h : Transfer x y a) (i j) :
    Gauge.map (algebraMap A L) ((a i).1 j).2 = ((y i).post j)⁻¹ * (x i).post j := by
  rw [← h.act,eq_inv_mul_iff_mul_eq]
  exact Tags.Framed.post_act ..

lemma map (h : Transfer x y a) (f : (i : R.I) → Tags.Hom (D i) (D' i))
    {g : A →+* B} (hg : ∀ i, (f i).base = g) :
    Transfer (fun i => (x i).map (f i)) (fun i => (y i).map (f i)) (Changes.map g a) := by
  have t (j : S.Panel) : g ((D j.1).tag j.2) = (D' j.1).tag j.2 := by
    rw [← hg j.1, Tags.Hom.tag]
  refine ⟨h.fit.map g t,fun i => ?_⟩
  rw [← h.act,Tags.Framed.map_act]
  cases hg i
  rfl

lemma of_string (hinj : Function.Injective (algebraMap A L))
    (hs : ∀ i, (x i).string = (y i).string) : ∃ a, Transfer x y a := by
  choose b hb using fun i => Tags.Framed.exists_act hinj (hs i)
  exact ⟨fun i => (fun j => ((b i).edge j).val,(b i).close),
    fun i j => ((b i).edge j).property,hb⟩

lemma unique (hinj : Function.Injective (algebraMap A L))
    (h : Transfer x y a) {b} (k : Transfer x y b) : a = b := by
  funext i
  exact Prod.ext (funext fun j => Prod.ext
      (Gauge.map_injective hinj ((h.src i j).trans (k.src i j).symm))
      (Gauge.map_injective hinj ((h.dst i j).trans (k.dst i j).symm)))
    (Gauge.map_injective hinj ((h.close i).trans (k.close i).symm))

end Transfer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
