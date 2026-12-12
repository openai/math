module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellPush
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorProduct

/-!
# Cell arrows under tensor product

Extension rules `Sends.pack`, `Pushes.pack`, `Pulls.pack`.
We work with the circuit notation (and `HasCellAction`) as this is what
downstream applications such as `Window` need.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Circuit Matrix
open scoped Kronecker

variable {ι : Type} [Sound] [HasCellAction] {W : Env ι} {d e : Bulk ι}
  {X Y Z T : ThermalReg W.thermalScale} {x : Cell W X} {y : Cell W Y}
  {z : Cell W Z} {t : Cell W T} {M : Mats Y.toFrame X} {N : Mats T.toFrame Z}

section

omit [Sound] [HasCellAction]

lemma pack_fits (W : Env ι) (X Y : ThermalReg W.thermalScale) (p : W.Fits X.bulk d) (q : W.Fits Y.bulk e) :
    W.Fits (X ◇ Y).bulk (d * e) :=
  (Pace.fits_of_eq (Reg.bulk_prod ..)).trans (p.mul q)

lemma pack_fits' (W : Env ι) (X Y : ThermalReg W.thermalScale) (p : W.Fits d X.bulk) (q : W.Fits e Y.bulk) :
    W.Fits (d * e) (X ◇ Y).bulk :=
  (p.mul q).trans (Pace.fits_of_eq (Reg.bulk_prod ..).symm)

end

lemma Cell.pack_plate
    {a : Rep W d X.toFrame} {b : Rep W e Y.toFrame}
    {p : W.Fits X.bulk d} {q : W.Fits Y.bulk e}
    (r : W.Fits d X.bulk) (s : W.Fits e Y.bulk)
    (ha : a.Small) (hb : b.Small)
    (hx : a.lat = x.plate p) (hy : b.lat = y.plate q) :
    (x ⊠ y).plate (pack_fits W X Y p q) = (a.prod b).lat := by
  have hx' : x.val = (a.rescale r).lat := by
    rw [Rep.rescale_lat, hx, rescale_plate, plate_self]
  have hy' : y.val = (b.rescale s).lat := by
    rw [Rep.rescale_lat, hy, rescale_plate, plate_self]
  rw [plate, pack_val x y (ha.rescale r) (hb.rescale s) hx' hy',
    ← Rep.rescale_lat, ← Rep.rescale_lat]
  rfl

lemma Cell.pulls_run (g : X ⇝ Y) (x : Cell W X) :
    Pulls x (run g x) g.mat :=
  (x.pushes_run g).pulls (U := g.back) g.backward

lemma Cell.pushes_swap (x : Cell W X) (y : Cell W Y) :
    Pushes (x ⊠ y) (y ⊠ x) (swapG : X ◇ Y ⇝ _).mat :=
  run_swap x y ▸ Cell.pushes_run swapG (x ⊠ y)

lemma Cell.pulls_swap (x : Cell W X) (y : Cell W Y) :
    Pulls (x ⊠ y) (y ⊠ x) (swapG : X ◇ Y ⇝ _).mat :=
  run_swap x y ▸ Cell.pulls_run swapG (x ⊠ y)

omit [Sound] [HasCellAction] in
private lemma swap_kron (U : ThermalReg W.thermalScale) (M : Mats Y.toFrame X) (i : ι) :
    (swapG : Y ◇ U ⇝ _).mat i *
      ((M i ⊗ₖ 1) * (swapG : U ◇ X ⇝ _).mat i) =
    (1 : Matrix (U i) (U i) ℂ) ⊗ₖ M i := by
  rw [MatrixIso.mat_swapG, MatrixIso.mat_swapG, Equiv.pmat_mul, Equiv.mul_pmat]
  ext a b
  exact mul_comm _ _

lemma Pulls.pack_left (h : Pulls x y M) (z : Cell W Z) :
    Pulls (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) := by
  have r := W.fits_refl X.bulk
  have s := W.fits_refl Z.bulk
  obtain ⟨b,hb,eb⟩ := y.small_plate h.peer.back
  obtain ⟨c,hc,ec⟩ := z.small_plate s
  have ea : (b.pull _ M h.inj).lat = x.plate r := by
    rw [Rep.pull_lat, eb]
    exact h.plate r
  apply Pulls.of_plate (h.peer.prod (.refl _)) (pack_fits' W X Z r s)
    (hs := fun i => (h.inj i).kron .one)
    (p := pack_fits W X Z r s) (q := pack_fits W Y Z h.peer.back s)
  rw [Cell.pack_plate r s (hb.pull ..) hc ea ec,
    Cell.pack_plate h.peer.fits s hb hc eb ec]
  exact (Rep.prod_pull ..).symm

lemma Pulls.pack_right (h : Pulls x y M) (z : Cell W Z) :
    Pulls (z ⊠ x) (z ⊠ y) (fun i => 1 ⊗ₖ M i) :=
  (((Cell.pulls_swap z x).trans (h.pack_left z)).trans (Cell.pulls_swap y z)).congr
    (swap_kron Z M)

lemma Pulls.pack (h : Pulls x y M) (k : Pulls z t N) :
    Pulls (x ⊠ z) (y ⊠ t) (fun i => M i ⊗ₖ N i) :=
  ((h.pack_left z).trans (k.pack_right y)).congr fun i => by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable [HasInterchange]

lemma Pushes.pack_left (h : Pushes x y M) (z : Cell W Z) :
    Pushes (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) := by
  have r := W.fits_refl Y.bulk
  have s := W.fits_refl Z.bulk
  obtain ⟨a,ha,ea⟩ := x.small_plate h.peer.fits
  obtain ⟨c,hc,ec⟩ := z.small_plate s
  have eb : (a.push _ M h.surj).lat = y.plate r := by
    rw [Rep.push_lat, ea]
    exact h.plate r
  apply Pushes.of_plate (h.peer.prod (.refl _)) (pack_fits' W Y Z r s)
    (hs := fun i => (h.surj i).kron .one)
    (p := pack_fits W X Z h.peer.fits s) (q := pack_fits W Y Z r s)
  rw [Cell.pack_plate h.peer.back s ha hc ea ec,
    Cell.pack_plate r s (ha.push ..) hc eb ec]
  exact (ha.prod_push hc (.reg ..) _ M h.surj).symm

lemma Pushes.pack_right (h : Pushes x y M) (z : Cell W Z) :
    Pushes (z ⊠ x) (z ⊠ y) (fun i => 1 ⊗ₖ M i) :=
  (((Cell.pushes_swap z x).trans (h.pack_left z)).trans (Cell.pushes_swap y z)).congr
    (swap_kron Z M)

lemma Pushes.pack (h : Pushes x y M) (k : Pushes z t N) :
    Pushes (x ⊠ z) (y ⊠ t) (fun i => M i ⊗ₖ N i) :=
  ((h.pack_left z).trans (k.pack_right y)).congr fun i => by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

lemma Sends.pack (h : Sends x y M) (k : Sends z t N) :
    Sends (x ⊠ z) (y ⊠ t) (fun i => M i ⊗ₖ N i) := by
  have r := W.fits_refl X.bulk
  have s := W.fits_refl Z.bulk
  obtain ⟨a,ha,ea⟩ := x.small_plate r
  obtain ⟨b,hb,eb⟩ := y.small_plate h.peer.back
  obtain ⟨c,hc,ec⟩ := z.small_plate s
  obtain ⟨d,hd,ed⟩ := t.small_plate k.peer.back
  apply Sends.of_plate (h.peer.prod k.peer)
    (pack_fits' W Y T h.peer.fits k.peer.fits)
    (p := pack_fits W X Z r s) (q := pack_fits W Y T h.peer.back k.peer.back)
  rw [Cell.pack_plate r s ha hc ea ec,
    Cell.pack_plate h.peer.fits k.peer.fits hb hd eb ed]
  apply Rep.prod_lat_arrow (ha.accurate hc) (.reg ..) (.reg ..)
  · rw [ea, eb]
    exact h.plate _
  · rw [ec, ed]
    exact k.plate _

lemma Sends.pack_left (h : Sends x y M) (z : Cell W Z) :
    Sends (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) :=
  h.pack (.refl z)

lemma Sends.pack_right (h : Sends x y M) (z : Cell W Z) :
    Sends (z ⊠ x) (z ⊠ y) (fun i => 1 ⊗ₖ M i) :=
  (Sends.refl z).pack h

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
