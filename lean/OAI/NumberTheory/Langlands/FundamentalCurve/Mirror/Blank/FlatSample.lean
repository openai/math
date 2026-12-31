module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SnapFull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curve

/-! The flat tape of scalar sections and saturated samples. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

namespace Blank

variable [Phases] [Division] [TorsionData] [UnaryLaws]

private lemma detect (d : ℤ) (u : P) {I : Type} [Fintype I] {e : I → P}
    (he : Function.Injective (red ∘ e)) (hd : d < Fintype.card I)
    {f} (hf : f ∈ code d u) (hz : ∀ i, f (e i) = 0) : f = 0 :=
  congrArg Subtype.val (eval_injective _ he hd
    (a₁:=⟨_,hf⟩) (a₂:=0) (funext fun _ => hz _))

def track (d : ℤ) (u : P) : Band P Unit where
  code _ := code d u
  finite := by
    classical
    obtain ⟨e, he⟩ := distinct (Fin (d.toNat+1))
    exact ⟨Finset.univ.image e, fun _ _ hf hz =>
      detect _ _ he (by rw [Fintype.card_fin]; omega) hf (fun _ => hz _ (by simp))⟩
  adr _ := ()

variable {C : Ac.{0}} [Abel C] [Space C] {X : C}
variable {d : ℤ} {u : P}

def sheet (X : C) (d : ℤ) (u : P) := (track d u).tape (Grid.idle _ X)

lemma basic {g} (hg : g ∈ code d u) (x : El X) :
    (fun s => g s • x) ∈ sheet X d u := by
  simpa [sheet,Band.send] using
    (track d u).mem_send (Grid.idle _ X) (fun _ => ⟨_,hg⟩) x


lemma expand {f} (hf : f ∈ sheet X d u) :
    ∃ (I : Type) (_ : Fintype I) (g : I → P → K0) (x : I → El X),
      (∀ i, g i ∈ code d u) ∧ ∀ s, f s = ∑ i, g i s • x i := by
  obtain ⟨I,_,w,x,h⟩ := ((track d u).weave _).expand hf
  exact ⟨I,‹_›,_,x,fun i => (w i 0).property,by simpa [Band.send] using h⟩

lemma linear {f} (hf : f ∈ sheet X d u) (l : El X →ₗ[K0] K0) :
    (fun s => l (f s)) ∈ code d u := by
  obtain ⟨I,_,g,x,hg,e⟩ := expand hf
  convert (code d u).sum_mem (t:=Finset.univ)
    (fun i _ => (code d u).smul_mem (l (x i)) (hg i)) using 1
  ext; simp [e,Finset.sum_apply,mul_comm]

lemma least {T : Tape P X}
    (h : ∀ g ∈ code d u, ∀ x, (fun s => g s • x) ∈ T) :
    sheet X d u ≤ T := by
  intro f hf; obtain ⟨_,_,_,_,hg,he⟩ := expand hf
  rw [funext he]; exact Tape.sum_values (fun i _ => h _ (hg i) _)

variable {I : Type} [Fintype I] {e : I → P}

lemma reads (he : Function.Injective (red ∘ e)) (hd : d < Fintype.card I) :
    (sheet X d u).Reads e :=
  fun _ hf => (track d u).detect _ (fun _ _ => detect _ _ he hd) hf



lemma good {S : Snap P X}
    (h : ∀ g ∈ code d u, ∀ x, S.good (fun s => g s • x)) :
    ∀ f ∈ sheet X d u, S.good f := by
  intro f hf; obtain ⟨_,_,_,_,hg,he⟩ := expand hf
  rw [funext he]; exact Snap.good_sum (fun i => h _ (hg i) _)

variable [Measured C]

lemma mass (X : C) (hd : 0 < d) (u) : (sheet X d u).mass = d * len C X := by
  refine ((track d u).mass _ (fun _ => UnaryLaws.finrank hd u)).trans ?_
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hd.le

end Blank

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
