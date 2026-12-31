module

public import OAI.NumberTheory.Langlands.Witt.Frame.FrameMap

/-! # Functoriality of the frame ring -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Witt

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]
  {L : Type*} [NormedCommRing L] [IsUltrametricDist L] [NormOneClass L]
  [NormPowClass L] [CharP L p] [PerfectRing L p]
  {M : Type*} [NormedCommRing M] [IsUltrametricDist M] [NormOneClass M]
  [NormPowClass M] [CharP M p] [PerfectRing M p]
  {f : unitBall K →+* unitBall L}
  {g : unitBall L →+* unitBall M} {c d : ℝ}

variable (p) in
/-- The map takes positive depths to at least a fixed positive multiple of
the depth. We include nonpositive depths too (there the condition is trivial). -/
structure DepthBound (f : unitBall K →+* unitBall L) (c : ℝ) : Prop where
  pos : 0 < c
  deep {x s} : Deep p x s → Deep p (f x) (c*s)

namespace DepthBound

section
omit [Fact p.Prime] [NormPowClass K] [NormPowClass L] [NormPowClass M]
  [CharP K p] [CharP L p] [CharP M p]
  [PerfectRing K p] [PerfectRing L p] [PerfectRing M p]

lemma of_rpow (hc : 0 < c) (h : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c) :
    DepthBound p f c where
  pos := hc
  deep {x s} hx := by
    rw [Deep, pRad, mul_comm, ← neg_mul, Real.rpow_mul (Nat.cast_nonneg p)]
    exact (h x).trans (Real.rpow_le_rpow (norm_nonneg _) hx hc.le)

lemma of_le (h : ∀ x, ‖f x‖ ≤ ‖x‖) : DepthBound p f 1 :=
  of_rpow zero_lt_one (by simpa only [Real.rpow_one])

lemma id : DepthBound p (RingHom.id (unitBall K)) 1 :=
  of_le (fun _ => le_rfl)

lemma comp (hg : DepthBound p g d) (hf : DepthBound p f c) :
    DepthBound p (g.comp f) (d*c) where
  pos := mul_pos hg.pos hf.pos
  deep hx := by rw [mul_assoc]; exact hg.deep (hf.deep hx)

end

lemma map_bracket (hf : DepthBound p f c) {x s} (hx : x ∈ bracket p K s) :
    WittVector.map f x ∈ bracket p L (c*s) := by
  apply mem_bracket.mpr
  intro i
  rw [WittVector.map_digit]
  exact hf.deep (mem_bracket.mp hx i)

lemma map_laurent (hf : DepthBound p f c) {x s} (hx : x ∈ Laurent.bracket p K s) :
    Laurent.map f x ∈ Laurent.bracket p L (c*s) := by
  apply Laurent.mem_bracket.mpr
  intro i
  rw [Laurent.digit_map]
  exact hf.deep (Laurent.mem_bracket.mp hx i)

end DepthBound

lemma map_frob (f : unitBall K →+* unitBall L) (x : WittVector p (unitBall K)) :
    WittVector.map f (frob x) = frob (WittVector.map f x) :=
  WittVector.ext (fun i => map_pow f (x.coeff i) p)

namespace Frame

/-- Functoriality along a depth-bounded homomorphism.
Independent of the constant: see `map_eq`. -/
def map (f : unitBall K →+* unitBall L) (hf : DepthBound p f c) :
    Frame p K →+* Frame p L :=
  lift (fun s => s/c) (of.comp (Laurent.map f)) (by
    intro s x hx
    apply of_mem_ideal.mpr
    simpa only [mul_div_cancel₀ _ hf.pos.ne'] using hf.map_laurent hx)

lemma map_of (hf : DepthBound p f c) (a : Laurent p (unitBall K)) :
    map f hf (of a) = of (Laurent.map f a) :=
  lift_of ..

lemma map_algebraMap (hf : DepthBound p f c) (x : WittVector p (unitBall K)) :
    map f hf (algebraMap _ (Frame p K) x) =
      algebraMap _ (Frame p L) (WittVector.map f x) := by
  rw [algebraMap_eq, map_of, Laurent.map_of]
  rfl

lemma map_ideal (hf : DepthBound p f c) {x s} (hx : x ∈ ideal p K s) :
    map f hf x ∈ ideal p L (c*s) := by
  unfold map
  apply lift_mem
  rwa [mul_div_cancel_left₀ _ hf.pos.ne']

lemma hom_ext_depth {u v : Frame p K →+* Frame p L} (hc : 0 < c) (hd : 0 < d)
    (hu : ∀ ⦃s x⦄, x ∈ ideal p K s → u x ∈ ideal p L (c*s))
    (hv : ∀ ⦃s x⦄, x ∈ ideal p K s → v x ∈ ideal p L (d*s))
    (he : ∀ x : WittVector p (unitBall K), u (algebraMap _ _ x) = v (algebraMap _ _ x)) :
    u = v := by
  apply hom_ext (fun s => max (s/c) (s/d))
  · intro s x hx
    simpa only [mul_div_cancel₀ _ hc.ne'] using hu (ideal_anti (le_max_left ..) hx)
  · intro s x hx
    simpa only [mul_div_cancel₀ _ hd.ne'] using hv (ideal_anti (le_max_right ..) hx)
  · have : u.comp of = v.comp of := Laurent.hom_ext he
    exact DFunLike.congr_fun this

lemma map_eq (hf : DepthBound p f c) (hf' : DepthBound p f d) :
    map f hf = map f hf' :=
  hom_ext_depth hf.pos hf'.pos (fun _ _ => map_ideal hf) (fun _ _ => map_ideal hf')
    (by simp only [map_algebraMap, implies_true])

lemma map_id :
    map (RingHom.id (unitBall K)) .id = RingHom.id (Frame p K) := by
  apply hom_ext_depth zero_lt_one zero_lt_one (fun _ _ => map_ideal .id)
  · intro s x hx; rw [one_mul]; exact hx
  · intro x
    rw [map_algebraMap]
    rfl

lemma map_comp (hg : DepthBound p g d) (hf : DepthBound p f c) :
    map (g.comp f) (hg.comp hf) = (map g hg).comp (map f hf) := by
  apply hom_ext_depth (hg.comp hf).pos (mul_pos hg.pos hf.pos) (fun _ _ => map_ideal _)
  · intro s x hx
    rw [mul_assoc]
    exact map_ideal hg (map_ideal hf hx)
  · intro x
    rw [RingHom.comp_apply, map_algebraMap, map_algebraMap, map_algebraMap]
    rfl

lemma map_frob (hf : DepthBound p f c) (x : Frame p K) :
    map f hf (frob x) = frob (map f hf x) := by
  suffices (map f hf).comp frob.toRingHom = frob.toRingHom.comp (map f hf) from
    DFunLike.congr_fun this x
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  apply hom_ext_depth (mul_pos hf.pos hp) (mul_pos hp hf.pos)
  · intro s x hx
    rw [mul_assoc]
    exact map_ideal hf (frob_mem_ideal.mpr hx)
  · intro s x hx
    rw [mul_assoc]
    exact frob_mem_ideal.mpr (map_ideal hf hx)
  · intro x
    change map f hf (frob (algebraMap _ _ x)) = frob (map f hf (algebraMap _ _ x))
    rw [map_algebraMap, frob_algebraMap, frob_algebraMap, map_algebraMap, Witt.map_frob]

end Frame
end OAI.NumberTheory.Langlands.Witt
