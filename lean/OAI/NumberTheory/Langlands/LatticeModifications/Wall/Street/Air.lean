module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Signal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

lemma map_frequency (f : A ⟶ B) : f (frequency c M x) = frequency c M (M.space.map f x) :=
  (T.map_eval _ f.hom _).trans (congrArg (fun t => T.eval t _) (M.param.map ..))

lemma dvd_frequency : M.param.val x ∣ frequency c M x := by
  let I := Ideal.span {M.param.val x}
  let f := Ideal.Quotient.mkₐ R.k I
  have h : f (M.param.val x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hh : f (frequency c M x) = 0 := by rw [frequency, T.map_eval, h, T.eval_zero]; rfl
  exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp hh)

lemma Sound.map {y : S.atlas ⊤ A} (hy : Sound M x y) (f : A ⟶ B) :
    Sound M (M.space.map f x) ((S.atlas ⊤).map f y) := by rw [Sound, Hom.naturality,
      Hom.naturality (M.map ≫ O.base), hy]

namespace Medium

variable (m : Medium c M u k)
include m

lemma le : (k : ℕ∞) ≤ O.level := by
  exact_mod_cast (Nat.le_add_right k k).trans m.high

lemma lt : (0 : ℕ∞) < O.level :=
  lt_of_lt_of_le (by exact_mod_cast m.pos) m.le

lemma sound (x : M.space A) : ∃ y, Sound M x y :=
  ⟨(S.pad m.lt ⊤).app _, forget_pad m.lt le_top _⟩

lemma top {r : A} (hr : u.ideal.val x ≤ Ideal.span {r}) : r ∣ frequency c M x ^ k :=
  (Ideal.mem_span_singleton.mp (hr (m.cap x))).trans (pow_dvd_pow_of_dvd dvd_frequency _)

lemma dvd (hr : u.ideal.val x ≤ Ideal.span {d.r}) :
    d.bar (frequency c M x) ∣ (R.p : d.A)^k :=
  d.bar_dvd k _ (m.top hr)

end Medium

namespace Radio

variable (ρ : Radio c M u k) (hr : u.ideal.val x ≤ Ideal.span {d.r})

include hr in
lemma silence (f : A ⟶ B) (hf : f d.r = 0) : u.ideal.val (M.space.map f x) = ⊥ := by
  rw [u.ideal.naturality]
  apply bot_unique ((Ideal.map_mono hr).trans _)
  rw [Ideal.map_span, Set.image_singleton, show f.hom d.r = 0 from hf]
  simp

def glow : Glow d k := fun f hf => ρ.send (M.space.map f x) (silence hr f hf)

lemma mild : Mild (ρ.glow hr) := by
  intro B C _ _ f g hf hg
  have eq := M.space.map_comp f g x
  have hu := silence hr (f ≫ g) hg
  rw [eq] at hu
  refine (ρ.naturality _ g _ hu).trans ?_
  show _ = ρ.send (M.space.map (f ≫ g) x) _
  congr 1
  exact eq.symm

lemma tune [PerfectRing A R.p] {y : S.atlas ⊤ A} (hy : Sound M x y) :
    ∃ g, Tune (ρ.medium.clear x d hr y hy) (ρ.glow hr) g :=
  Street.tune (ρ.mild hr) ρ.medium.pos (ρ.medium.top hr) _ _ fun f hf =>
    ρ.fire _ (silence hr f hf) _ (hy.map f)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio
