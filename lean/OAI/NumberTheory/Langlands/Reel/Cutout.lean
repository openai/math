module

public import OAI.NumberTheory.Langlands.Reel.Broadcast

/-!
# Induced colors on the mask
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands RepresentationTheory.Langlands
open _root_.Filter
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {C : Reel K}
    {D : Hub} {I : Type} [Fintype I] [DecidableEq I]


abbrev Temp (C : Reel K) (D : Hub) (I : Type) :=
  ∀ k, C.A k → Matrix I I (D.W k)

variable {S : OpenSubgroup (AbsGal ℚ)}

structure Cutout (m : MatRep (integers D.K) S I) where
  ix : Type
  [finite : Fintype ix]
  [dec : DecidableEq ix]
  big : Band D ix
  cut : I → ix
  mask (g : S) : (big g).submatrix cut cut = m g
  zero (g) : g ∉ S → (big g).submatrix cut cut = 0

attribute [instance] Cutout.finite Cutout.dec

structure Glows (m : MatRep (integers D.K) S I) (V : Temp C D I) : Prop where
  mask (k) (g : S) : V k ((C.F k).proj g) = (m g).map (Word.mk k)
  zero (k a) : C.dye k a ≠ 1 → V k a = 0

omit [Fintype I] [DecidableEq I] in
structure Playback (F : C.Film D) (V : Temp C D I) (W : C.Encoder D.ℓ) (e : ℕ) : Prop where
  face (k) : W.Realizes k (fun g => (F.omega k g).val ^ e • V k g)
  back (k) : W.Realizes k (fun g => (F.omega k g).val ^ e • V k g⁻¹)

variable {F : C.Film D} {m : MatRep (integers D.K) S I} {V : Temp C D I}
    (a : Cutout m)

namespace Cutout

def filmInk : Ink D S where
  ι := a.ix
  mat := a.big.comp S.subtype

def Caught (C : Reel K) (n : ℕ) : Prop :=
  ∀ k, a.filmInk.Hit (n+k) (C.F k)

lemma mask_mk (k) (g : S) :
    (encode a.big k g).submatrix a.cut a.cut = (m g).map (Word.mk k) := by
  rw [← a.mask]; rfl

lemma zero_mk (k) {g} (h : g ∉ S) :
    (encode a.big k g).submatrix a.cut a.cut = 0 := by
  change ((a.big g).submatrix a.cut a.cut).map (Word.mk k) = _
  rw [a.zero g h,Matrix.map_zero _ (map_zero _)]

lemma slot (r : C.Reads S) (v : Glows m V) (k) (g) :
    V k ((C.F k).proj g) = (encode a.big k g).submatrix a.cut a.cut := by
  by_cases h : g ∈ S
  · exact (v.mask k ⟨_,h⟩).trans (a.mask_mk _ _).symm
  rw [v.zero _ _ (mt (r.dye _ _).mp h), a.zero_mk k h]

variable {a} {n : ℕ}

lemma Caught.recorded (h : a.Caught C n) (r : C.Reads S) : Recorded C a.big := by
  intro k g l e
  let M := encode a.big k
  let z : S := ⟨g/l, (r.dye k _).mp (by simp [e])⟩
  have hz : M z = M 1 := ((h k).down (Nat.le_add_left ..) z 1 (by simp [z,e]))
  calc
    M g = M ((z : AbsGal ℚ) * l) := by rw [show (z : AbsGal ℚ) * l = g from div_mul_cancel ..]
    _ = M l := by rw [map_mul,hz,map_one,one_mul]

lemma Caught.read (h : a.Caught C n) (k) {l} (le : l ≤ n+k)
    (g g' : S) (e : (C.F k).proj g = (C.F k).proj g') :
    (m g).map (Word.mk l) = (m g').map (Word.mk l) := by
  rw [← a.mask_mk,← a.mask_mk]
  exact congrArg (fun M : Matrix a.ix a.ix (D.W l) => M.submatrix a.cut a.cut) ((h k).down le g g' e)

lemma Caught.glows (h : a.Caught C n) (r : C.Reads S) :
    ∃ V : Temp C D I, Glows m V := by
  choose s e using fun k => (C.F k).surjective_proj
  let V k b := (encode a.big k (s k b)).submatrix a.cut a.cut
  refine ⟨V,fun k g => ?_,fun k b z => a.zero_mk k (fun m => z ?_)⟩
  · unfold V
    rw [h.recorded r k _ (g : AbsGal ℚ) (e k _),a.mask_mk]
  · exact e k b ▸ (r.dye _ _).mpr m

end Cutout

open _root_.Matrix

variable {M : Band D I}

lemma Recorded.dual (h : Recorded C M) : Recorded C M.dual :=
  fun k _ _ e => congrArg transpose (h k _ _ (by simp [e]))

lemma twist_mk (f : F.Standard) (M : Band D I) (e k g) :
    encode (M.twist (tint D e)) k g =
      (F.omega k ((C.F k).proj g)).val ^ e • encode M k g := by
  rw [f,← map_pow]
  ext i j
  exact map_mul (Word.mk k) ((D.cyc g)^e) (M g i j)

lemma Recorded.twist (h : Recorded C M) (f : F.Standard) (e) :
    Recorded C (M.twist (tint D e)) := by
  intro k g l s; rw [twist_mk f,twist_mk f,h k g l s,s]


lemma line_encode (f : F.Standard) (e k g) (i j : Unit) :
    encode (MatRep.line (tint D e)) k g i j =
      (F.omega k ((C.F k).proj g)).val ^ e := by
  rw [f,← map_pow]
  change Word.mk k (MatRep.line _ g i j) = _
  rw [MatRep.line_entry]; rfl

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : QpBar ℓ ≃+* ℂ} {j : Port D ι}


def Cutout.RealCost (j : Port D ι) (e : ℕ) : Prop :=
  Green j (a.big.twist (tint D e)) ∧ Green j (a.big.dual.twist (tint D e))

variable (air : Air C j)

lemma Air.playback {a : Cutout m} {n e} (x : a.RealCost j e) (f : F.Standard)
    (h : a.Caught C n) (r : C.Reads S) (v : Glows m V) :
    ∀ᶠ W in air.waves, Playback F V W e := by
  have b := h.recorded r
  filter_upwards [air.play x.1 (b.twist f e),air.play x.2 (b.dual.twist f e)]
    with W t t'
  constructor
  · exact fun k => t.realizes (submat a.cut) (fun g => by
      rw [a.slot r v,twist_mk f]; rfl)
  · intro k
    let T : Matrix a.ix a.ix (D.W k) →+ Matrix I I (D.W k) :=
      ⟨⟨fun N => Nᵀ.submatrix a.cut a.cut,rfl⟩,fun _ _ => rfl⟩
    refine t'.realizes T (fun g => ?_)
    rw [← map_inv,a.slot r v,twist_mk f]; rfl

variable [GeoAPI]

lemma Cutout.cost (h : Captured j a.big) : ∀ᶠ e in atTop, a.RealCost j e :=
  h.twist.and h.dual.twist

lemma Air.scalar (f : F.Standard) (e) :
    ∀ᶠ W in air.waves, ∀ k, W.Realizes k (fun g => (F.omega k g).val ^ e) := by
  have r : Recorded C (MatRep.line (tint D e)) := by
    intro k g l h; ext; rw [line_encode f,line_encode f,h]
  filter_upwards [air.play (.line ..) r] with W t k
  exact t.realizes ⟨⟨fun M => M () (),rfl⟩,fun _ _ => rfl⟩
    (fun _ => (line_encode f _ _ _ () ()).symm)

end OAI.NumberTheory.Langlands.Reel
