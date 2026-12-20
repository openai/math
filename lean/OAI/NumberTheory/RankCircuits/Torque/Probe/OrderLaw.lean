module

public import OAI.NumberTheory.RankCircuits.Torque.Probe.Spin
public import OAI.NumberTheory.RankCircuits.Torque.Probe.LiftOrder
public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Motion
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Archive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
set_option synthInstance.maxSize 4096


private lemma strand_order {S L : Type} [Fintype S] [Finite L] [DecidableEq S]
    {m} (R : Rail S m) {k} (hk : R.Fits k) {power} (h : R.Affine power)
    {left right : S → Bool} {d}
    (a : ∀ i j, left i → right j → d ≤ (R.index i).val - (R.index j).val) :
    UniversalOrder (Pas.strand L (stencil left * R.decode k))
      (Pas.strand L (R.encode * stencil right))
      Prod.snd (fun i => power i.1) d := by
  classical
  let := Fintype.ofFinite L
  unfold UniversalOrder
  rw [show Fintype.ofFinite (S × L) = instFintypeProd S L from Subsingleton.elim ..]
  intro A _ I u hu i j
  convert R.strand_ideal hk h left right a I u hu i j using 1
  congr!

variable (z : Archive)

@[internal] def mast (P : zMat z.Spect) : z.main.intSquare :=
  ★(Pas.strand _ P)

lemma mast_cast (P : zMat z.Spect) : z.main.fromInt (mast z P) = z.hawser.map P := by
  change _ = z.k.hawser (Rest z) P
  standardize
  symm; apply Pas.strand_map _ _ (Int.castRingHom _)
  exact map_zero _

lemma Rail.affine_neg {S : Type} {m} (R : Rail S m) {k} (h : R.Affine k) :
    R.Affine (-k) := by
  intro s; obtain ⟨a,b,e⟩ := h s
  exact ⟨-a,-b, fun i => by rw [Pi.neg_apply, e]; ring⟩

namespace Rotor
variable {z} {m : ℕˢ}

@[internal] def Apart {S : NSA.Obj.{0}} (D : Rotor S m) (l r : Swatch S) (d : ℕˢ) :=
  ∀ i j, l i = std true → r j = std true → d ≤ hval (D.index i) - hval (D.index j)

variable {D : Rotor z.Spect m} {t : ℝˢ}

lemma Valid.mast_order (h : D.Valid t) (s : D.Sized)
    {l r d} (apart : D.Apart l r d) :
    z.main.HasOrder (mast z (zMask l * D.decode)) (mast z (D.encode * zMask r))
      (core z) (charge z (-D.k)) d := by
  have p := h.affine
  have g := h.fits s
  have f := (inferInstance : HFinite (Rest z))
  standardize with p g apart f
  exact strand_order _ g (D.rail.affine_neg p) apart

end Rotor
end OAI.NumberTheory.RankCircuits.Prism
