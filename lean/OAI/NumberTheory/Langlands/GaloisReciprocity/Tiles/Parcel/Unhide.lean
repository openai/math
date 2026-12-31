module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Arena
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Thaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Undoing the negative call

A digit increment is exactly a hot masked reading. Undoing
the y shift sends the digit path to its plain version at no cost.
The discrepancy between the initial state and a cold reading
pays *once* for the final path norm.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage Port


section
variable {K : Sky} {S : Static} {F : Surface K S}
  {X : Shape K} (p : Pixel X) (h : F.SlotLaw)
  {A : Alphabet} (g : p.pane → Perm A)

include h

lemma rotate_dist (x y : (F.slot X).Flag A) :
    dist (p.rotate g x) (p.rotate g y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [(p.split h).dist_sq_eq, (p.split h).dist_sq_eq x y]
  simp_rw [Pixel.rotate, p.proj_fuse h, dist_rename]

lemma rotate_zero : p.rotate (F := F) g 0 = 0 := by
  apply p.flag_ext h; intro i
  rw [Pixel.rotate, p.proj_fuse h, Beam.flag_zero, rename, Rack.run_zero]

end

namespace Arena

variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}
  {P : Panel D} {S : Selection P} {n : ℕ} [NeZero n] (A : Arena S n)

variable (b : Band)

/-- Extend the negative y shift, pixel by pixel. -/
def wrap (i : L.pane .low b) : Perm A.All :=
  duo (A.H.shift A.u b i) 1

def readingPort := A.word_y.pair

lemma start_rotate (h : L.F.SlotLaw) :
    A.start b = (L.pix .low b).rotate (A.wrap b) (A.plain b) := by
  apply (L.pix .low b).flag_ext h; intro i
  have c : Coasts A.front (A.H.shift A.u b i) (A.wrap b i) := fun _ _ => rfl
  unfold start HideSensor.call Pixel.rotate plain
  rw [Beam.flag_run, Pixel.proj_fuse _ h, Pixel.proj_fuse _ h, Beam.flag_run,
    c.renamed]

lemma wrap_port (i : L.pane .low b) :
    A.word.trans (pull (A.wrap b i)) =
      (hide S.Word n (L.dir .low b M.d i) A.u).trans A.readingPort := by
  let v := fun w => col n (L.dir .low b M.d i) (A.u w)
  apply Port.ext
  rintro ⟨⟨⟨w,d⟩,o,y⟩,t⟩ w'
  change ((((w',d),o,
           ((Equiv.addRight (-v w')).symm ((y : Fin M.r → ZMod n) + -v w))),t) : A.All) =
         (((w',d),o,(y : Fin M.r → ZMod n) - v w + v w'),t)
  simp [sub_eq_add_neg]

/-- Raw shifted positive or negative reading, painted from pixels. -/
lemma wrap_play (h : L.F.SlotLaw) (t : ℝ) :
    (L.pix .low b).rotate (A.wrap b)
      ((L.slot .low b).play (L.tag A.word t)) =
      (L.slot .low b).run A.readingPort
        ((L.pix .low b).paint L.F (fun i =>
          L.tag (hide S.Word n (L.dir .low b M.d i) A.u) t)) := by
  apply (L.pix .low b).flag_ext h; intro i
  rw [Pixel.rotate, Pixel.proj_fuse _ h, Beam.flag_play, Beam.flag_run, Pixel.proj_paint _ h]
  unfold rename Stage.tag
  rw [← Screen.play_run, ← Screen.play_run, ← Climate.tag_trans, ← Climate.tag_trans, wrap_port]

private lemma reveals (i : Fin S.len) (j : Fin A.h) :
    Reveals S.Letter A.word i (A.digitPort i j) := by
  refine ⟨_, A.mask i j, (A.word_mask i j).symm,
    fun d => Equiv.addLeft (d : ZMod (S.ℓ i)), fun _ => rfl⟩

def cold (J : ℕ) := (L.slot .low b).play (L.tag A.word (-temp J))

variable {A} {K J : ℕ} {F : ℝ}

/-- Temperatures match and we have a good negative sensor. -/
structure Awake (A : Arena S n) (K : ℕ) (F : ℝ) (J : ℕ) : Prop where
  slot : L.F.SlotLaw
  climate : L.C.Valid
  good : A.H.Good A.u K F J
  gain : 0 ≤ A.gain
  temp_eq : A.gain * temp N = temp J

namespace Awake

variable (h : A.Awake K F J)
include h

lemma hot (i : Fin S.len) (j : Fin A.h) :
    A.click b i j = (L.slot .low b).play (L.tag (A.digitPort i j) (temp J)) := by
  unfold click bead Panel.button Stage.tag
  rw [Rack.run_scale, ← Screen.play_run, ← Screen.play_scale, ← h.temp_eq,
    ← h.climate.scale_tag _ _ h.gain]; rfl

lemma fixed (i : Fin S.len) (j : Fin A.h) {X : Screen L.S}
    (p : Beam (L.slot .low b) X)
    (g : Perm A.All) (word : ∀ z, A.word.get (g z) = A.word.get z)
    (mask : ∀ z, (A.mask i j).get (g z) = (A.mask i j).get z) :
    rename g (p.flag (A.click b i j)) = p.flag (A.click b i j) := by
  rw [h.hot, Beam.flag_play, rename, ← Screen.play_run, Stage.tag, ← Climate.tag_trans]
  apply congrArg; apply h.climate.tag_eq_hot (temp_nonneg _)
  intro z y
  simp only [get_trans, pull, digitPort, mounted_get, word, mask]

lemma bare_path (i : Fin (S.len+1)) :
    (L.pix .low b).rotate (A.wrap b) (A.bare b i) = A.path b i := by
  rw [path, A.start_rotate b h.slot]
  apply march_map
  intro k j x
  let p := L.pix .low b
  apply p.flag_ext h.slot; intro u
  rw [Pixel.rotate, p.proj_fuse h.slot, p.proj_add h.slot, p.proj_add h.slot, Pixel.rotate,
    p.proj_fuse h.slot, rename_add, Beam.flag_scale, rename_scale,
    h.fixed _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)]

variable {b}

lemma close (hb : FitsBand F b) :
    dist (A.plain b) (A.cold b J) ≤ K * √(F / log J) := by
  let p := (left S.Word A.H.W).trans (left _ A.H.Grid)
  unfold plain cold Stage.tag
  rw [show A.word = p.trans A.front from rfl, Climate.tag_trans, Screen.play_run, Rack.dist_run]
  exact h.good.close hb

lemma wrapped (hb : FitsBand F b) :
    dist (A.start b) ((L.slot .low b).run A.readingPort
        ((L.pix .low b).paint L.F (fun i =>
          L.tag (hide S.Word n (L.dir .low b M.d i) A.u) (-temp J)))) ≤ K * √(F / log J) := by
  rw [A.start_rotate b h.slot, ← A.wrap_play b h.slot, rotate_dist _ h.slot]
  exact h.close hb

lemma path_norm (i : Fin (S.len+1)) :
    dist (A.path b i) 0 = dist (A.bare b i) 0 := by
  nth_rw 1 [← h.bare_path, ← rotate_zero (L.pix .low b) h.slot (A.wrap b)]
  rw [rotate_dist _ h.slot]

lemma final_bound (hb : FitsBand F b) :
    dist (A.path b (Fin.last _)) 0 ≤ K * √(F / log J) := by
  rw [h.path_norm]
  exact (thaw_final _ h.climate _ A.word (temp_nonneg _) (A.click b)
    (fun i j => ⟨_, A.reveals i j, h.hot b i j⟩) _).trans (h.close hb)

lemma bounded (hb : FitsBand F b) (i : Fin S.len) (j : Fin (A.h+1)) :
    dist (hop (A.bare b i.castSucc) (A.click b i) j) 0 ≤
      K * √(F / log J) + dist (A.cold b J) 0 :=
  (thaw_bounded _ h.climate _ A.word (temp_nonneg _) (A.click b)
    (fun i j => ⟨_, A.reveals i j, h.hot b i j⟩) _ i j).trans (add_le_add (h.close hb) le_rfl)

end Awake

end Arena

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
