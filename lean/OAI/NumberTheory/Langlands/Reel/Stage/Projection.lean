module

public import OAI.NumberTheory.Langlands.Reel.Cutout
public import OAI.NumberTheory.Langlands.Reel.Hidden

/-!
# Projecting a stage onto hidden readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel.Stage

open ArithmeticGeometry.Langlands
open _root_.Filter Set
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {C : Reel K}
    {D : Hub} {S : OpenSubgroup (AbsGal ℚ)} {n m : ℕ}
    {b : Stage (integers D.K) S n m}
    {F : C.Film D} {τ : C.Tint D n} {Y : C.Hidden D n m}


structure Shows (b : Stage (integers D.K) S n m) (τ : C.Tint D n) (Y : C.Hidden D n m) :
    Prop where
  reads : C.Reads S
  V (k) (g : S) : τ.V k ((C.F k).proj g) = (b.V g).map (Word.mk k)
  O (k) (g : S) : Y.O k ((C.F k).proj g) = (b.O g).map (Word.mk k)
  zero (k g) : C.dye k g ≠ 1 → Y.O k g = 0

def Tracks (b : Stage (integers D.K) S n m) (C : Reel K) (l : ℕ) : Prop :=
  ∀ k, ∀ g g' : S, (C.F k).proj g = (C.F k).proj g' →
    (b.V g).map (Word.mk (l+k)) = (b.V g').map (Word.mk (l+k)) ∧
    (b.O g).map (Word.mk (l+k)) = (b.O g').map (Word.mk (l+k))

namespace Shows

variable (h : b.Shows τ Y)
include h

lemma valid (v : b.Valid) : Y.Valid τ := by
  refine ⟨h.zero,fun k g m => ⟨b.T.map (Word.mk k),?_⟩,?_⟩
  · obtain ⟨g,rfl⟩ := h.reads.dye_surj k m
    rw [h.O,← Matrix.map_mul,v.surj, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro k f g r s
    obtain ⟨f,rfl⟩ := h.reads.dye_surj k r
    obtain ⟨g,rfl⟩ := h.reads.dye_surj k s
    have p : Y.O k 1 = (b.O 1).map (Word.mk k) := by simpa only [OneMemClass.coe_one,map_one] using h.O k 1
    rw [Hidden.kick,h.O k f,h.O k g,h.V,p,← map_mul]
    change Y.O k ((C.F k).proj ↑(f*g)) = _
    rw [h.O,v.mult,Matrix.map_add _ (map_add _),Matrix.map_sub _ (map_sub _),Matrix.map_mul,Matrix.map_mul]

lemma tilde (v : b.Valid) (k g) :
    Y.tilde τ k g = Y.O k g⁻¹ * b.J.map (Word.mk k) := by
  rw [Hidden.tilde]; by_cases d : C.dye k g = 1
  · obtain ⟨g,rfl⟩ := h.reads.dye_surj k d
    rw [← map_inv,h.O]
    change τ.V k ((C.F k).proj ↑(g⁻¹)) * _ = Y.O k ((C.F k).proj ↑(g⁻¹)) * _
    rw [h.V,h.O,← Matrix.map_mul,← Matrix.map_mul,v.tilde]
  rw [h.zero _ _ d,h.zero _ g⁻¹ (by simpa using d), Matrix.zero_mul, Matrix.mul_zero]

end Shows

variable {L : Temp C D (HiddenDim n m)}

def project (b : Stage (integers D.K) S n m) (L : Temp C D (HiddenDim n m)) :
    C.Hidden D n m :=
  ⟨fun k g => b.P.map (Word.mk k) * L k g⟩

lemma shows (r : C.Reads S) (v : Glows b.V τ.V) (u : Glows b.R L) :
    b.Shows τ (b.project L) := by
  refine ⟨r,v.mask,fun k g => ?_,fun k g d => ?_⟩
  · simp [project,O,u.mask,Matrix.map_mul]
  · simp [project,u.zero k g d]

variable {W : C.Encoder D.ℓ} {d N : ℕ}

private lemma mul_l {k e : ℕ} (f : C.A k → C.A k)
    (t : W.Realizes k (fun g => (F.omega k g).val ^ e • L k (f g)))
    (b : Stage (integers D.K) S n m) :
    W.Realizes k (fun g => (F.omega k g).val ^ e • (b.project L).O k (f g)) := by
  let A := b.P.map (Word.mk k)
  have s : W.Realizes k (fun g => A * ((F.omega k g).val ^ e • L k (f g))) :=
    t.map ⟨⟨fun M => A * M, Matrix.mul_zero _⟩,fun _ _ => Matrix.mul_add ..⟩
  simp_rw [Matrix.mul_smul] at s
  exact s

private lemma flip {k e : ℕ} (f : C.A k → C.A k)
    (h : b.Shows τ Y) (v : b.Valid)
    (t : W.Realizes k (fun g => (F.omega k g).val ^ e • Y.O k (f g)⁻¹)) :
    W.Realizes k (fun g => (F.omega k g).val ^ e • Y.tilde τ k (f g)) := by
  simp_rw [h.tilde v,← Matrix.smul_mul]
  exact t.map ⟨⟨fun M => M * b.J.map (Word.mk k),Matrix.zero_mul _⟩,fun _ _ => Matrix.add_mul ..⟩

lemma palette (h : b.Shows τ (b.project L)) (v : b.Valid)
    (u : ∀ e ∈ Icc d N, Playback F τ.V W e ∧ Playback F L W e)
    (s : ∀ e ∈ Iic N, ∀ k, W.Realizes k (fun g => (F.omega k g).val ^ e)) :
    (b.project L).Palette F τ W d N := by
  refine {
    scalar := fun k e p => s e p k
    O := fun k e p => mul_l id ((u e p).2.face k) _
    O_inv := fun k e p => mul_l Inv.inv ((u e p).2.back k) _
    tilde := fun k e p => flip id h v (mul_l Inv.inv ((u e p).2.back k) _)
    tilde_inv := fun k e p => flip Inv.inv h v ?_
    V := fun k e p => (u e p).1.face k
    V_inv := fun k e p => (u e p).1.back k
  }
  simp_rw [inv_inv]
  exact mul_l id ((u e p).2.face k) _

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : QpBar ℓ ≃+* ℂ} {j : Port D ι}

variable {a : Cutout b.V} {z : Cutout b.R} {l : ℕ}

omit [PeriodRings] in
lemma tracks (x : a.Caught C l) (y : z.Caught C l) : b.Tracks C l := by
  intro k g g' e
  refine ⟨x.read k le_rfl _ _ e,?_⟩
  rw [O,O,Matrix.map_mul,Matrix.map_mul,y.read k le_rfl _ _ e]


theorem hidden [GeoAPI] (v : b.Valid) (r : C.Reads S)
    (x : a.Caught C l) (y : z.Caught C l)
    (gx : Captured j a.big) (gy : Captured j z.big)
    (t : Glows b.V τ.V) (f : F.Standard) :
    ∃ Y, b.Shows τ Y ∧ ∀ᶠ d in atTop, ∀ N, ∃ W,
      Y.Palette F τ W d N ∧ W.Certified := by
  obtain ⟨L,u⟩ := y.glows r
  have sh := shows r t u
  refine ⟨_,sh,?_⟩
  obtain ⟨d₀,cost⟩ := eventually_atTop.mp ((a.cost gx).and (z.cost gy))
  obtain ⟨w⟩ := air C j
  filter_upwards [eventually_ge_atTop d₀] with d hd N
  have p : ∀ᶠ W in w.waves, ∀ e ∈ Icc d N, Playback F τ.V W e ∧ Playback F L W e := by
    refine (eventually_all_finite (finite_Icc ..)).mpr fun e he => ?_
    obtain ⟨c,c'⟩ := cost e (hd.trans he.1)
    exact (w.playback c f x r t).and (w.playback c' f y r u)
  have s : ∀ᶠ W in w.waves, ∀ e ∈ Iic N, ∀ k, W.Realizes k (fun g => (F.omega k g).val ^ e) :=
    (eventually_all_finite (finite_Iic _)).mpr fun _ _ => w.scalar f _
  obtain ⟨W,ce,p,s⟩ := (w.cert.and (p.and s)).exists
  exact ⟨W,palette sh v p s,ce⟩

end OAI.NumberTheory.Langlands.Reel.Stage
