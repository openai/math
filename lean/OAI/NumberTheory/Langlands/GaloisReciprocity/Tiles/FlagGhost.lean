module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.GhostOps
public import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Flags modulo negligible errors
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

instance {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] :
    SectorPlus (Score2 L) :=
  ⟨fun x y => (x.coneAdd_eq y).symm⟩

open Logic.Langlands.Pulse

variable [Scope] [Clock]

section

variable {L : ∀ [Tick], Type*} [∀ [Tick], CompleteLattice L]
  [∀ [Tick], Ranked L] [∀ [Tick], CutOK L]
  (x y : ∀ [Tick], Score2 L)

lemma dot_pair : dot x y = ink (x.pair y) := by
  apply ink_congr; pulse; exact x.pairing_eq y

lemma dot_scale_std {c : ℝ} (h : 0 ≤ c) :
    dot (x.scale c) y = uf.std c * dot x y := by
  simpa only [Score2.dilate_eq] using dot_dilate_std h x y

variable {x y}

lemma Tame.dot_scale (h : Tame x) (g : Tame y) {c : ∀ [Tick], ℝ}
    (hc : 0 ≤ glim c) (hcm : Moderate base (glim c)) :
    dot (x.scale c) y = ink c * dot x y := by
  have : Moderate base (glim (pairing x y)) := moderate_ink.mp (h.mdot g)
  rw [dot,dot, ← ink_mul hcm this]
  apply ink_congr; pulse [hc] with h
  rw [← Score2.dilate_eq]
  exact pairing_dilate x y h

lemma Tame.scale (h : Tame x) {c : ∀ [Tick], ℝ}
    (hc : 0 ≤ glim c) (hcm : Moderate base (glim c)) :
    Tame (x.scale c) := by
  rw [tame_iff]
  have : glim (dist (x.scale c) 0) = glim c * glim (dist x 0) := by
    pulse [hc] with h
    rw [←Score2.dilate_eq]
    exact dist_dilate_zero x h
  exact this ▸ hcm.mul (tame_iff.mp h)

lemma Hazy.scale (h : Hazy x y) {c : ∀ [Tick], ℝ}
    (hc : 0 ≤ glim c) (hcm : Moderate base (glim c)) :
    Hazy (x.scale c) (y.scale c) := by
  rw [hazy_iff]
  have : glim (dist (x.scale c) (y.scale c)) = glim c * glim (dist x y) := by
    pulse [hc] with h
    rw [← Score2.dilate_eq, ← Score2.dilate_eq]
    exact dist_dilate x y h
  exact this ▸ hcm.mul_negligible (hazy_iff.mp h)

end

variable {A B : ∀ [Tick], Alphabet}

section

variable {R : ∀ [Tick], Rack}
variable (p : ∀ [Tick], Port A B)
variable (x y : ∀ [Tick], R.Flag A)

lemma dot_run : dot (R.run p x) (R.run p y) = dot x y := by
  rw [dot_pair,dot_pair]; apply ink_congr; pulse
  exact R.pair_run p x y

lemma gap_run : gap (R.run p x) (R.run p y) = gap x y := by
  apply ink_congr; pulse
  exact R.dist_run p x y

lemma gap2_run : gap2 (R.run p x) (R.run p y) = gap2 x y := by
  apply ink_congr; pulse
  rw [Rack.dist_run]

lemma preserve_run : Preserve (fun x => R.run p x) :=
  ⟨fun x => dot_run p x x, fun x y => (dot_run p x y).ge⟩

variable {x y}

lemma Tame.run (h : Tame x) : Tame (R.run p x) := (preserve_run p).tame h

lemma Hazy.run (h : Hazy x y) : Hazy (R.run p x) (R.run p y) :=
  (preserve_run p).hazy h

lemma Opp.run (h : Opp x y) : Opp (R.run p x) (R.run p y) := by
  refine opp_iff.mpr ⟨h.one.run p, h.two.run p,?_⟩
  rw [dot_run,dot_run,dot_run]
  exact (opp_iff.mp h).2.2

lemma Along.run {z : ∀ [Tick], R.Flag A} (h : Along x y z) :
    Along (R.run p x) (R.run p y) (R.run p z) :=
  (preserve_run p).along (h.opp.run p) h

end

variable {S : ∀ [Tick], Static}

section

variable {X : ∀ [Tick], Screen S}
variable (hx : Often (X.rank = 1))
variable (x y : ∀ [Tick], S.Flag A)
include hx

lemma dot_play : dot (X.play x) (X.play y) = dot x y := by
  rw [dot_pair,dot_pair]; apply ink_congr; pulse [hx] with h
  rw [Screen.pair_play,h,one_mul]

lemma gap_play : gap (X.play x) (X.play y) = gap x y := by
  apply ink_congr; pulse [hx] with h
  rw [Screen.dist_play,h,one_mul]

lemma gap2_play : gap2 (X.play x) (X.play y) = gap2 x y := by
  apply ink_congr; pulse [hx] with h
  rw [Screen.dist_play,h,one_mul]

lemma preserve_play : Preserve (fun x : S.Flag A => X.play x) :=
  ⟨fun x => dot_play hx x x, fun x y => (dot_play hx x y).ge⟩

variable {x y}

lemma Tame.play (h : Tame x) : Tame (X.play x) := (preserve_play hx).tame h

lemma Hazy.play (h : Hazy x y) : Hazy (X.play x) (X.play y) :=
  (preserve_play hx).hazy h

lemma Opp.play (h : Opp x y) : Opp (X.play x) (X.play y) := by
  refine opp_iff.mpr ⟨h.one.play hx,h.two.play hx,?_⟩
  rw [dot_play hx, dot_play hx, dot_play hx]
  exact (opp_iff.mp h).2.2

lemma Along.play {z : ∀ [Tick], S.Flag A} (h : Along x y z) :
    Along (X.play x) (X.play y) (X.play z) :=
  (preserve_play hx).along (h.opp.play hx) h

end

section

variable {X Y : ∀ [Tick], Screen S}
variable {b : ∀ [Tick], Beam X Y} (hy : Often (Y.rank = 1))
variable {u v : ∀ [Tick], S.Flag A} (ho : Opp u v)
variable {x : ∀ [Tick], X.Flag A}
variable (g : Along (X.play u) (X.play v) x)
include hy ho g

lemma Preserve.along_play
    (h : Preserve (fun x : X.Flag A => b.flag x)) :
    Along (Y.play u) (Y.play v) (b.flag x) := by
  have q : Opp (b.flag (X.play u)) (b.flag (X.play v)) := by
    simpa using ho.play hy
  simpa using h.along q g

lemma Preserve.translate_play
    (h : Preserve (fun x : X.Flag A => b.flag x)) :
    Hazy (b.flag (x+X.play u)) (b.flag x + Y.play u) := by
  have q : Opp (b.flag (X.play u)) (b.flag (X.play v)) := by
    simpa using ho.play hy
  simpa using h.plus_along q g

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
