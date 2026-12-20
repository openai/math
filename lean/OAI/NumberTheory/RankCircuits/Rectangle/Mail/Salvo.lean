/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Braid
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Salvage
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Value

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

open Spectrum DeskTheory WPrism.Ray
variable {S : Scene} {α : Type}

namespace Cabin
variable {P} (X : Cabin P)

variable {L : Type}
local notation "I" => Gal(K/ℚ) × L

variable {X} [Fintype L]
variable {r : (L → P.F) →ₗ[P.T] (L → P.F)} {A : Gal(K/ℚ) → Matrix L L K}

lemma Letter.offset (letter : X.Letter r A) (int : ∀ σ, Integral (A σ)) (x y : L → 𝓞 K)
    {K₁ : P.Rack L} (base : lanes L X.lat ≤ K₁) (maps : lanes L X.lat ≤ K₁.comap r) :
    (fun i : I => Over.ofR P.R (Track.act (A i.1) x i.2 - y i.2)) ∈ X.weave K₁ := by
  refine X.weave_in ((lanes_mono _ (P.on_lat X.code)).trans base)
    (y := r (cast P x) - cast P y)
    (sub_mem (maps (X.cast_lat x)) (base (X.cast_lat y))) (fun σ i => ?_)
  rw [← P.κ_of,Pi.sub_apply]
  push_cast
  rw [map_sub,map_sub,map_sub]
  congr 1
  simpa using letter.label (d := 1) (σ := σ) (by simpa using int σ) x i

lemma Letter.value [Finite α] (letter : X.Letter r A) (int : ∀ σ, Integral (A σ))
    (D : P.Pane)
    {K₁ : P.Rack L} (base : lanes L X.lat ≤ K₁) (maps : lanes L X.lat ≤ K₁.comap r)
    (pk : ∀ u ∈ lanes L X.sep, (↑(P.pp ^ D.k) : P.F) • u ∈ K₁)
    (ud : ∀ u ∈ lanes L X.sep, (↑(P.uu ^ D.d) : P.F) • u ∈ K₁)
    (w : World S p α) (E : Frame S) (c : Band)
    (z : α → I → 𝓞 K) (x y : α → L → 𝓞 K)
    (tag : ∀ σ i, P.overMap w.M.A (X.beta σ) ∣
      wave w E c (fun a => z a (σ,i) + y a i - Track.act (A σ) (x a) i)) :
    Value D w E c z (P.len K₁ (lanes L X.sep)) := by
  classical
  have g : lanes L X.ghost ≤ K₁ := (lanes_mono _ (P.on_lat X.code)).trans base
  refine ⟨_,X.weave_floor D pk ud, ?_,(X.weave_cost g).ge⟩
  let R : Ray P S := ⟨D,E,c⟩
  refine R.salvage w (y := fun a i => Track.act (A i.1) (x a) i.2 - y a i.2)
    (fun a => letter.offset int _ _ base maps) (X.warp g) ?_
  rintro ⟨σ,i⟩; simp only [sub_sub_eq_add_sub]; exact tag σ i

end Cabin
end OAI.NumberTheory.RankCircuits.Square
