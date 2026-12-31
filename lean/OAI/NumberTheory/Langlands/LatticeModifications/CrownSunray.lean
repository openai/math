module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Prismatic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dial.Seat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume

/-!
A chamber palette as a dial and its rays.

The surface width determined by colours on a face is their pigment
mixing, projected by bleed-then-span onto panel widths. On an ordinary
quake this takes the orthant minus zero to valid widths as soon as each
positive combination is Bold. When the directions also span
(e.g., bounded lifts of panel axes), we therefore get a valid dial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Supply

namespace Wall.Dial

variable {R : Roster} {T : Shape R} {σ : Type} {M : ℝ}

def Basis (d : Dial T σ) (M : ℝ) : Prop :=
  ∀ j, ∃ x, d.width x = Pi.single j 1 ∧ ∀ a, |x a| ≤ M

variable {d : Dial T σ}

lemma Basis.surjective (hd : d.Basis M) : Function.Surjective d.width := by
  intro y
  choose x hx _ using hd
  refine ⟨∑ j, y j • x j, ?_⟩
  ext i
  simp [map_sum, hx, Pi.single_apply]

lemma Basis.valid (hd : d.Basis M) (hσ : Nonempty σ)
    (hv : ∀ x, 0 < x → T.ValidWidth (d.width x)) : d.Valid := by
  refine ⟨hσ, fun h h' => hv _ (lt_of_le_of_ne h (Ne.symm h')), ?_⟩
  refine ⟨fun j => principalWidth j.2, ?_, hd.surjective _⟩
  convert T.valid_principal using 1
  ext j
  simp [Lab.qr_apply, Shape.principal]

end Wall.Dial

namespace Rise

variable {l : S.Scope p} {I : Type} {g : Rise l I}

theorem Prism.base (ho : g.Ordinary) {i : I} {d : Bool} {w}
    (hw : g.Prism i d w) : g.Prism i false w := by
  cases d
  · exact hw
  · unfold Prism
    let a := g.y i
    let b : S.QuakeShape :=
      { a with order := fun _ => a.order true, nodup := fun _ => a.nodup _, mem := fun _ => a.mem _ }
    have he : a = b := by
      refine FieldSetup.QuakeShape.ext (funext ?_) rfl
      intro d; cases d
      · exact ho i
      · rfl
    rw [show g.y i = b from he]
    exact hw

theorem Bright.valid [Fintype I] [DecidableEq I] (ho : g.Ordinary)
    {x} (hx : g.Bright x) :
    (g.shape g.base).ValidWidth (g.width g.base (g.sumPair x)) := by
  intro i
  change g.Prism i false (g.sectionAt false i x + g.sectionAt true i x)
  obtain ⟨h, d, h'⟩ := hx i
  cases d
  · exact h'.add' ((h true).imp_right (fun t => t.base ho))
  · rw [add_comm]
    exact (h'.base ho).add' (h false)

end Rise

namespace FieldSetup.Scope.Quake

variable {l : S.Scope p} (q : l.Quake)

abbrev dyer (h : q.SoundWave) (f : Face)
    (paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ) :
    (f → ℝ) →ₗ[ℝ] (q.rise h).Palette :=
  (q.rise h).split.comp (LinearMap.pi (fun _ => paint))

def Brackets (f : Face) (paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ) : Prop :=
  ∀ x, 0 < x → S.clock.Bold p q.shape.order (paint x)

theorem brackets_paint (f : Face) (s : Schedule S.clock)
    (h : ∀ c ∈ f, S.clock.Strict (q.shape.order (s.side c)) (s.color c) ∧
      S.clock.Spread (Real.log p) (s.color c)) :
    q.Brackets f (s.paint f) := by
  intro x hx
  exact ClockData.bold_tint _ _ _ x hx (fun i _ => h i i.property)

variable (h : q.SoundWave)

def dial (f : Face) (paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ) :
    Dial (q.form h) f where
  width :=
    let g := q.rise h
    (g.width g.base).toLinearMap.comp (g.sumPair.comp (q.dyer h f paint))

abbrev ray : (q.form h).Panel ≃ S.clock.Panel := {
  toFun := fun j => (q.arr false).panelEquiv j.2
  invFun := fun j => ⟨(), (q.arr false).panelEquiv.symm j⟩
  left_inv := by rintro ⟨_,_⟩; exact congrArg _ (Equiv.symm_apply_apply _ _)
  right_inv := Equiv.apply_symm_apply _
}

theorem dial_width (f paint x j) :
    (q.dial h f paint).width x j =
      S.clock.span (S.clock.bleed (paint x)) (q.ray h j) :=
  (q.rise h).sumPair_split (fun _ => paint x) ((), q.ray h j)

variable {f : Face} {paint : (f → ℝ) →ₗ[ℝ] S.clock.Pigment → ℝ}

theorem dial_basis {M}
    (hb : ∀ j, ∃ x, S.clock.span (S.clock.bleed (paint x)) = Pi.single j 1 ∧
      ∀ a, |x a| ≤ M) :
    (q.dial h f paint).Basis M := by
  intro j
  obtain ⟨x, hx, hd⟩ := hb (q.ray h j)
  refine ⟨x, ?_, hd⟩
  ext k
  rw [dial_width, hx, Pi.single_apply, Pi.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem dial_valid {M} (ho : q.shape.Ordinary) (hf : f.Nonempty)
    (hP : q.Brackets f paint) (hb : (q.dial h f paint).Basis M) :
    (q.dial h f paint).Valid := by
  apply hb.valid hf.coe_sort
  intro x hx
  apply Rise.Bright.valid (g := q.rise h) (x := q.dyer h f paint x) (fun _ => ho)
  apply (q.rise h).bright_split (fun _ => paint x)
  exact fun _ => hP _ hx

end FieldSetup.Scope.Quake
end OAI.NumberTheory.Langlands.LatticeModifications
