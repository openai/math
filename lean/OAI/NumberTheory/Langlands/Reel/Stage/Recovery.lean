module

public import OAI.NumberTheory.Langlands.Reel.Stage.Projection

/-!
# Recovery from first-digit readings
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Reel.Stage

open ArithmeticGeometry.Langlands MeasureTheory.Langlands
open _root_.Filter Set
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {C : Reel K}
    {D : Hub} {S : OpenSubgroup (AbsGal ℚ)} {n m : ℕ}
    {b : Stage (integers D.K) S n m}
    {F : C.Film D} {τ : C.Tint D n} {Y : C.Hidden D n m}

open _root_.MeasureTheory

def chance (C : Reel K) : ℝ := (Nat.card (C.A 1) : ℝ)⁻¹

lemma chance_pos (C : Reel K) : 0 < chance C := by
  unfold chance; exact inv_pos.mpr (by exact_mod_cast Nat.card_pos)

/-- Fixed positive chance for labels coming from a prescribed width-one class. -/
lemma chance_le {k} {P : C.G k → Prop} (a : C.A 1)
    (h : ∀ l (g : AbsGal ℚ), (C.F 1).proj g = a → (C.F k).proj g = C.label k l → P l) :
    chance C ≤ (haarProb (C.G k)).real {l | P l} := by
  choose z ez using (C.F 1).surjective_proj
  choose u eu using fun i => C.label_surjective k ((C.F k).proj (z i))
  let s := {l | P l}
  have cover : (univ : Set (C.G k)) ⊆ ⋃ i : C.A 1, (u i * ·) ⁻¹' s := by
    intro l _
    obtain ⟨g,e⟩ := (C.F k).surjective_proj (C.label k l)
    exact mem_iUnion.mpr ⟨a / (C.F 1).proj g,h _ (z (a / (C.F 1).proj g) * g) (by simp [ez]) (by simp [eu,e])⟩

  let := Fintype.ofFinite (C.A 1)
  have t := (measureReal_mono (μ := haarProb (C.G k)) cover).trans
    (measureReal_iUnion_fintype_le _)
  have p : 0 < (Nat.card (C.A 1) : ℝ) := by exact_mod_cast Nat.card_pos
  apply (mul_le_mul_iff_right₀ p).mp
  rw [chance, mul_inv_cancel₀ p.ne']
  simp_rw [measureReal_def,measure_preimage_mul] at t
  simpa [measureReal_def,Nat.card_eq_fintype_card,s] using t

lemma Detect.span {G I J A B : Type} [DecidableEq J] [Fintype J]
    [CommRing A] [CommRing B] {o : G → Matrix I J A}
    (d : Detect o) (f : A →+* B) (x : J → B)
    (h : ∀ g, ((o g).map f).mulVec x = 0) : x = 0 := by
  funext j
  obtain ⟨g,i,r⟩ := d j
  simpa [Matrix.mulVec,dotProduct,r,apply_ite] using congrFun (h g) i

lemma down {I J : Type} {l k : ℕ} (le : l ≤ k)
    (a : Matrix I J (integers D.K)) :
    (a.map (Word.mk k)).map (Word.reduce le) = a.map (Word.mk l) :=
  Matrix.ext fun _ _ => Word.reduce_mk le _

lemma Shows.recovers (h : b.Shows τ Y) (d : Detect b.O) : Y.Recovers := by
  refine ⟨_,chance_pos C,fun k hk x hx => d.span (Word.mk 1) _ (fun g => hx _ ?_)⟩
  apply chance_le ((C.F 1).proj g)⁻¹
  intro l σ e r
  have e' : (C.F 1).proj σ⁻¹ = (C.F 1).proj g := by simp [e]
  have m : σ⁻¹ ∈ S := (h.reads.dye 1 _).mp
    (e'.symm ▸ (h.reads.dye 1 _).mpr g.property)
  let v : S := ⟨_,m⟩
  constructor
  · rw [← C.dye_label,← r]
    exact (h.reads.dye _ _).mpr (by simpa using m)
  rw [← r,← map_inv,h.O k v,down,← h.O,← h.O,e']

end OAI.NumberTheory.Langlands.Reel.Stage
