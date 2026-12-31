module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Map
public import OAI.NumberTheory.Langlands.Witt.FrameFunctor

/-! # Functoriality of Witt tag systems -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K

variable
  {L : Type} [NormedCommRing L] [IsUltrametricDist L] [NormOneClass L]
  [NormPowClass L] [CharP L p] [PerfectRing L p]
  {M : Type} [NormedCommRing M] [IsUltrametricDist M] [NormOneClass M]
  [NormPowClass M] [CharP M p] [PerfectRing M p]
  {f : unitBall K →+* unitBall L} {g : unitBall L →+* unitBall M}
  {c d : ℝ}

namespace Tags

lemma map_depth (hf : DepthBound p f c) {s x} (hx : x ∈ depth p K s) :
    Frame.map f hf x ∈ depth p L (c*s) := by
  rw [depth, mul_div_assoc]
  exact Frame.map_ideal hf hx

lemma map_integralDepth (hf : DepthBound p f c) {s x} (hx : x ∈ integralDepth p K s) :
    WittVector.map f x ∈ integralDepth p L (c*s) := by
  rw [integralDepth, mul_div_assoc]
  exact hf.map_bracket hx

end Tags

namespace Tag

def map (f : unitBall K →+* unitBall L) (hf : DepthBound p f c) (t : Tag p K) :
    Tag p L where
  α := WittVector.map f t.α
  deep := by
    obtain ⟨s, hs, h⟩ := t.deep
    exact ⟨_, mul_pos hf.pos hs,
      by simpa only [map_sub, map_natCast] using Tags.map_integralDepth hf h⟩

@[simp] lemma map_α (hf : DepthBound p f c) (t : Tag p K) :
    (t.map f hf).α = WittVector.map f t.α := rfl

lemma map_z (hf : DepthBound p f c) (t : Tag p K) :
    Units.map (Frame.map f hf).toMonoidHom t.z = (t.map f hf).z :=
  Units.ext (Frame.map_algebraMap hf t.α)

lemma map_id (t : Tag p K) : t.map (RingHom.id _) .id = t := rfl

lemma map_comp (hg : DepthBound p g d) (hf : DepthBound p f c) (t : Tag p K) :
    t.map (g.comp f) (hg.comp hf) = (t.map f hf).map g hg := rfl

lemma map_residual (hf : DepthBound p f c) :
    (residual p K).map f hf = residual p L :=
  Tag.ext (map_natCast (WittVector.map f) p)

lemma map_standard (hf : DepthBound p f c) (q : unitBall K)
    (hq : ‖q‖ < 1) (h' : ‖f q‖ < 1) :
    (standard p q hq).map f hf = standard p (f q) h' := by
  apply Tag.ext
  rw [map_α, standard_α, standard_α, map_sub, map_natCast, WittVector.map_teichmuller]

end Tag

namespace Tags

/-- Map from a depth bound, between specified tag systems. -/
def wittHom (π : E ≃ E) (hf : DepthBound p f c)
    {z : P.Panel → A} {hz}
    {z' : P.Panel → WittVector p (unitBall L)} {hz'}
    (ht : ∀ i, WittVector.map f (z i) = z' i) :
    Hom (witt P π z hz) (witt P π z' hz') where
  base := WittVector.map f
  ambient := Frame.map f hf
  square := Frame.map_algebraMap hf
  tag := ht
  perm := rfl
  frobA := Witt.map_frob f
  frob := Frame.map_frob hf

def ofTagMap (π : E ≃ E) (hf : DepthBound p f c) (t : P.Panel → Tag p K) :
    Hom (ofTag P π t) (ofTag P π (fun i => (t i).map f hf)) :=
  wittHom π hf (fun _ => rfl)

end Tags
end OAI.NumberTheory.Langlands.LatticeModifications
