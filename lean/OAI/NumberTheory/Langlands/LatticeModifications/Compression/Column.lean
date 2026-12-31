module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
import OAI.NumberTheory.Langlands.ThermalMaps
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# A trial as a digit position plus independent ray

Thus any test closed under rays and tensor/gate inputs is preserved
on passing from digit inputs to the raw trial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab Crop

variable {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {w : ℝ} {m : Msg ι B M} {J : Mark ι B D}
    [FiniteAPI]

lemma Stage.Valid.column {s : Stage ι B} (hs : s.Valid m J)
    (g : Good H w) (hJ : J.Valid) :
    ∃ (L : Lab finiteKit) (b : RayBeam (State H L)) (e : Gate _ (D.lab.prod L)),
      ∀ T (x : State H D.lab), Caps D x 0 T →
        push e (s.input m J T x) = x ⊗ₑ b.point T := by
  have hc := FiniteAPI.covers hJ hs.covers
  obtain ⟨R,P,d,hd⟩ := hc.chart
  let e := (s.coord m).trans
    (((d.trans (.swap12 ..)).prod (.refl _)).trans (.assoc ..))
  let bN : RayBeam (State H (s.b.noise.lab.prod M)) :=
    { point := s.b.state H m.smooth
      variance := dist (s.b.state H m.smooth 1) 0 ^ 2
      start := (g.state_ray ..).2
      ray := fun a b => by rw [g.state_dist _ _ a b,mul_pow,sq_abs] }
  refine ⟨_, ((stripe H R 1).tens (0 : RayBeam (State H P))).tens bN, e, ?_⟩
  intro T x h
  unfold e
  rw [push_trans, Stage.input, push_push_symm, push_trans, push_prod, push_trans,
    hc.signal hd g h, push_swap12, push_refl, push_assoc]
  simp only [RayBeam.tens, stripe, one_mul]
  rfl

lemma Trial.Good.column {t : Trial ι B M} {ε : ℝ} (ht : t.Good m J ε)
    (g : Compression.Good H w) (hJ : J.Valid) :
    ∃ (L : Lab finiteKit) (b : RayBeam (State H L)) (e : Gate _ (D.lab.prod L)),
      ∀ T (x : State H D.lab), Caps D x 0 T →
        push e (t.input m J T x) = x ⊗ₑ b.point T :=
  ht.valid.column g (t.mark_valid hJ)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
